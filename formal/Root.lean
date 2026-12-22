import Composition
import Tree

/-!
A graph-level start for §8. No orientation of the construction order
around the chosen root is necessary for this part.
-/
namespace KTreeGraph
open Composition

variable {G : Graph} {k a n : Nat}

private theorem available {L : List (Fin n)} (short : L.length < n) :
    ∃ i, i ∉ L := by
  apply Classical.byContradiction
  intro none
  have sub : List.finRange n ⊆ L := by
    intro i _
    exact Classical.byContradiction fun miss => none ⟨i, miss⟩
  have le := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange] at le
  omega

/-- Give any prescribed vertex a private colour and an odd witness.
Every later neighbour can avoid the current witness at a, since the
private colour is already forbidden on the face in that case. -/
theorem KTree.private_root (tree : KTree k G) (positive : 0 < k) (ha : a ∈ G.verts) :
    ∃ c : Coloring (k+2), Proper G c ∧ OddAt G c a ∧
      ∀ v ∈ G.verts, c v = c a → v = a := by
  induction tree with
  | @base s nd size =>
    have t := KTree.base nd size
    obtain ⟨f, pf⟩ := t.canonical_exists
    let c : Coloring (k+2) := fun v => (f v).castSucc
    have p : Proper (complete s) c := by
      intro x y e eq
      exact pf e (Fin.castSucc_inj.mp eq)
    change a ∈ s at ha
    have pos : 0 < (s.erase a).length := by rw [List.length_erase_of_mem ha]; omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨ne, m⟩ := nd.mem_erase_iff.mp hy
    refine ⟨c, p, t.simple.oddAt_of_unique (complete_adj.mpr ⟨ha,m,ne.symm⟩) ?_, ?_⟩
    · intro z hz e
      exact Classical.byContradiction fun nzy =>
        p (complete_adj.mpr ⟨(complete_adj.mp hz).2.1,m,nzy⟩) e
    · intro v hv eq
      exact Classical.byContradiction fun nva =>
        p (complete_adj.mpr ⟨hv,ha,nva⟩) eq
  | @step G v s prev fresh face size ih =>
    have next := KTree.step prev fresh face size
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨f, pf⟩ := prev.canonical_exists
      let c : Coloring (k+2) := fun v => (f v).castSucc
      have p : Proper G c := fun _ _ e eq => pf e (Fin.castSucc_inj.mp eq)
      let last := Fin.last (k+1)
      have free (u : Nat) : c u ≠ last := fun h => (Nat.ne_of_lt (f u).isLt) (congrArg Fin.val h)
      have miss : last ∉ s.map c := by
        intro h
        obtain ⟨u,_,he⟩ := List.mem_map.mp h
        exact free u he
      have pn := prev.extend p fresh face miss
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (show 0 < s.length by omega)
      refine ⟨_, pn, next.simple.oddAt_of_unique ((prev.new_neighbors fresh face y).mpr hy) ?_, ?_⟩
      · intro z hz eq
        have m := (prev.new_neighbors fresh face z).mp hz
        exact Classical.byContradiction fun ne => pn.restrict (face.pair m hy ne) eq
      · intro x _ eq
        apply Classical.byContradiction
        intro ne
        exact free x (by simpa [ne] using eq)
    obtain ⟨c,p,⟨i,odd⟩,unique⟩ := ih ha
    let avoid := if a ∈ s then i else c a
    obtain ⟨b,hb⟩ := available (L := avoid :: s.map c) (by simp [size])
    simp only [List.mem_cons, not_or] at hb
    obtain ⟨ne, miss⟩ := hb
    have ba : b ≠ c a := by
      by_cases m : a ∈ s
      · exact fun eq => miss (List.mem_map.mpr ⟨a,m,eq.symm⟩)
      · simpa [avoid,m] using ne
    have av : a ≠ v := fun e => fresh (e ▸ ha)
    refine ⟨_,prev.extend p fresh face miss,⟨i,?_⟩,?_⟩
    · rw [prev.attach_count fresh _ ha]
      by_cases m : a ∈ s
      · have bi : b ≠ i := by simpa [avoid,m] using ne
        simpa [bi] using odd
      · simpa [m] using odd
    intro x hx eq
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (ba (by simpa [av] using eq)).elim
    have xv : x ≠ v := fun e => fresh (e ▸ hx)
    exact unique x hx (by simpa [av, xv] using eq)

/-- A geometric sufficient condition for an arm vertex, independent of
the current parity at the boundary. -/
def HasWitness (G : Graph) (u : Nat) :=
  ∃ b, G.Adj u b ∧ ∀ z, G.Adj u z → z ≠ b → G.Adj z b

theorem HasWitness.odd {u : Nat} {c : Coloring n} (h : HasWitness G u)
    (s : Simple G) (p : Proper G c) : OddAt G c u := by
  obtain ⟨b,e,seen⟩ := h
  exact s.oddAt_of_unique e fun z hz eq =>
    Classical.byContradiction fun ne => p (seen z hz ne) eq

/-- No branch recursive hypothesis is needed if the region outside the
closed neighbourhood of the root consists of witnessed vertices. -/
theorem KTree.odd_with_witnesses (tree : KTree k G) (positive : 0 < k) (ha : a ∈ G.verts)
    (arms : ∀ u ∈ G.verts, u ≠ a → ¬ G.Adj u a → HasWitness G u) :
    OddColorable G (k+2) := by
  obtain ⟨c,p,odd,one⟩ := tree.private_root positive ha
  refine ⟨c,p,?_⟩
  intro u hu
  by_cases e : u = a
  · exact e.symm ▸ odd
  by_cases adj : G.Adj u a
  · exact tree.simple.oddAt_of_unique adj (fun z hz => one z (tree.simple.ends hz).2.1)
  exact (arms u hu e adj).odd tree.simple p

/-- Conditional reduction of the sharp upper bound to the existence of
the separated regions, their local refinements and the rooted arm data.
No initial colouring or initial row condition is assumed. -/
theorem KTree.from_steps {I : Type} (tree : KTree k G) (positive : 0 < k)
    (Z : I → Zone G) (rank : I → Nat)
    (localStep : ∀ i, ∀ e : Coloring (k+2), Ready (Z i) e → Nonempty (Step Z rank i e))
    (i : I) (cl : Clique G (Z i).boundary)
    (ha : a ∈ (Z i).boundary)
    (live : ∀ b, (Z i).full = some b → a ∈ b.face)
    (arms : ∀ u ∈ G.verts, (Z i).inside u = false → u ∉ (Z i).boundary → HasWitness G u)
    (valid : ∀ u, (Z i).inside u = true → u ∈ G.verts) :
    OddColorable G (k+2) := by
  obtain ⟨c,p,odd,one⟩ := tree.private_root positive (cl.subset ha)
  have st : stable (Z i) c := by
    refine ⟨c a, ?_, fun b hb => ⟨a,live b hb,ha,rfl⟩⟩
    intro v hv eq
    rw [one v (valid v hv) eq, (Z i).disjoint a ha] at hv
    contradiction
  have good : goodOn G c (Z i).boundary := by
    intro v hv
    by_cases ne : v = a
    · exact ne.symm ▸ odd
    exact tree.simple.oddAt_of_unique (cl.pair hv ha ne)
      fun z hz => one z (tree.simple.ends hz).2.1
  exact at_root Z tree.simple rank localStep i c ⟨p, good, st.now⟩
    fun u hu h off => (arms u hu h off).odd tree.simple p

end KTreeGraph
