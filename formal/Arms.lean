import Tree

/-!
R286 §1. Arms are sequences of actual vertex attachments, not sequences
of parity vectors. Every step records the current clique and the fresh
vertex. The next birth face lies in the bag just constructed.
-/

namespace KTreeGraph

variable {G F : Graph} {k n b v x : Nat} {s t u O : List Nat} {c : Coloring n}

theorem Simple.count_unique (sg : Simple G) {x y : Nat} (adj : G.Adj x y)
    (unique : ∀ z, G.Adj x z → c z = c y → z = y) :
    multiplicity G c x (c y) = 1 := by
  have count : multiplicity G c x (c y) = G.verts.count y := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro z _
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => unique z h.1 h.2, fun e => e.symm ▸ And.intro adj rfl⟩
  rw [count, sg.nodup.count, if_pos (sg.ends adj).2.1]

namespace ArmProof

private theorem spare {l : List (Fin n)} (short : l.length < n) : ∃ i, i ∉ l := by
  apply Classical.byContradiction
  intro none
  have sub : List.finRange n ⊆ l := by
    intro i _
    exact Classical.byContradiction fun bad => none ⟨i, bad⟩
  have le := (List.nodup_finRange n).length_le_of_subset sub
  rw [List.length_finRange] at le
  omega

def put (c : Coloring n) (v : Nat) (i : Fin n) : Coloring n :=
  fun y => if y = v then i else c y

/-- Even if x currently has zero row, the two spare colours suffice. -/
theorem protect (tree : KTree k G) (fresh : v ∉ G.verts) (cl : Clique G s)
    (size : s.length = k) (c : Coloring (k+2)) (hx : x ∈ s) :
    ∃ i, i ∉ s.map c ∧ OddAt (attach G v s) (put c v i) x := by
  obtain ⟨i, hi⟩ := spare (l := s.map c) (by simp [size])
  obtain ⟨j, hj⟩ := spare (l := i :: s.map c) (by simp [size])
  have ji : j ≠ i := fun eq => hj (List.mem_cons.mpr (.inl eq))
  by_cases odd : multiplicity G c x i % 2 = 1
  · refine ⟨j, fun h => hj (.tail _ h), i, ?_⟩
    unfold put
    rw [tree.attach_count fresh _ (cl.subset hx)]
    simpa [ji] using odd
  refine ⟨i, hi, i, ?_⟩
  unfold put
  rw [tree.attach_count fresh _ (cl.subset hx), if_pos ⟨hx, rfl⟩]
  omega

/-- O is the list of vertices present before reattachment. -/
structure Ready (G : Graph) (O s : List Nat) (b : Nat) (c : Coloring n) : Prop where
  inside : O ⊆ G.verts
  proper : Proper G c
  past : ∀ y ∈ G.verts, y ∉ s → OddAt G c y
  witness : ∀ y ∈ G.verts, y ∉ O → multiplicity G c y (c b) = 1

theorem next_count (tree : KTree k G) (fresh : v ∉ G.verts) (cl : Clique G s)
    (size : s.length = k) (hb : b ∈ s) (old : Ready G O s b c)
    {i : Fin n} (miss : i ∉ s.map c) :
    ∀ y ∈ (attach G v s).verts, y ∉ O →
      multiplicity (attach G v s) (put c v i) y (put c v i b) = 1 := by
  have bv : b ≠ v := fun eq => fresh (eq ▸ cl.subset hb)
  have diff : i ≠ c b := fun eq => miss (List.mem_map.mpr ⟨b, hb, eq.symm⟩)
  intro y hy ho
  rcases List.mem_cons.mp hy with rfl | hy
  · have step := KTree.step tree fresh cl size
    have proper : Proper (attach G y s) (put c y i) := tree.extend old.proper fresh cl miss
    apply step.simple.count_unique ((tree.new_neighbors fresh cl b).mpr hb)
    intro z hz eq
    have hz' := (tree.new_neighbors fresh cl z).mp hz
    exact Classical.byContradiction fun ne => proper.restrict (cl.pair hz' hb ne) eq
  unfold put
  rw [if_neg bv, tree.attach_count fresh _ hy]
  simp [diff, old.witness y hy ho]

theorem advance (tree : KTree k G) (fresh : v ∉ G.verts) (cl : Clique G s)
    (size : s.length = k) (hb : b ∈ s) {c : Coloring (k+2)}
    (old : Ready G O s b c) (hx : x ∈ s)
    (leaving : ∀ y ∈ s, y ∈ O → y ∉ t → y = x) :
    ∃ d : Coloring (k+2), Ready (attach G v s) O t b d ∧ ∀ y ∈ G.verts, d y = c y := by
  obtain ⟨i, miss, saved⟩ := protect tree fresh cl size c hx
  have witness := next_count tree fresh cl size hb old miss
  refine ⟨put c v i, ⟨fun _ h => .tail _ (old.inside h),
    tree.extend old.proper fresh cl miss, ?_, witness⟩, ?_⟩
  · intro y hy gone
    by_cases orig : y ∈ O
    · have mem := old.inside orig
      by_cases active : y ∈ s
      · exact (leaving y active orig gone).symm ▸ saved
      obtain ⟨j, odd⟩ := old.past y mem active
      refine ⟨j, ?_⟩
      unfold put
      rw [tree.attach_count fresh _ mem]
      simpa [active] using odd
    exact ⟨_, by rw [witness y hy orig]⟩
  intro y hy
  exact if_neg (fun e : y = v => fresh (e ▸ hy))

/-- The two k-faces are in the same (k+1)-bag. At most one member of
the current face can be absent from the next face. -/
theorem exit_seat (hb : b ∈ s) (size : s.length = k) (next : t.length = k)
    (nd : t.Nodup) (sub : t ⊆ v :: s) :
    ∃ x ∈ s, ∀ y ∈ s, y ∉ t → y = x := by
  by_cases omitted : ∃ x ∈ s, x ∉ t
  · obtain ⟨x, hx, nx⟩ := omitted
    refine ⟨x, hx, ?_⟩
    intro y hy ny
    apply Classical.byContradiction
    intro ne
    have nd' : (y :: x :: t).Nodup :=
      List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim ne ny,
        List.nodup_cons.mpr ⟨nx, nd⟩⟩
    have incl : y :: x :: t ⊆ v :: s := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact .tail _ hy
      rcases List.mem_cons.mp h with rfl | h
      · exact .tail _ hx
      exact sub h
    have le := nd'.length_le_of_subset incl
    simp only [List.length_cons, size, next] at le
    omega
  exact ⟨b, hb, fun y hy ny => (omitted ⟨y, hy, ny⟩).elim⟩

end ArmProof


/-- A nonempty sequence of birth faces, with b present throughout.
The final two indices record the resulting graph and last birth face. -/
inductive Arm (k b : Nat) : Graph → List Nat → Graph → List Nat → Prop
  | last {G : Graph} {v : Nat} {s : List Nat}
      (fresh : v ∉ G.verts) (cl : Clique G s) (size : s.length = k) (hb : b ∈ s) :
      Arm k b G s (attach G v s) s
  | more {G F : Graph} {v : Nat} {s t u : List Nat}
      (fresh : v ∉ G.verts) (cl : Clique G s) (size : s.length = k) (hb : b ∈ s)
      (next : t ⊆ v :: s) (tail : Arm k b (attach G v s) t F u) :
      Arm k b G s F u

namespace Arm
open ArmProof

theorem initial (p : Arm k b G s F u) : Clique G s ∧ s.length = k ∧ b ∈ s := by
  cases p with
  | last _ cl size hb | more _ cl size hb _ _ => exact ⟨cl, size, hb⟩

theorem final_tree (p : Arm k b G s F u) (tree : KTree k G) : KTree k F := by
  induction p with
  | last fresh cl size _ => exact .step tree fresh cl size
  | more fresh cl size _ _ _ ih => exact ih (.step tree fresh cl size)

/-- No vertex already present in the old graph can re-enter after leaving. -/
theorem retained (p : Arm k b G s F u) (old : x ∈ G.verts) (final : x ∈ u) :
    x ∈ s := by
  induction p with
  | last => exact final
  | more fresh _ _ _ next _ ih =>
    have m := next (ih (.tail _ old) final)
    exact (List.mem_cons.mp m).resolve_left (fun eq => fresh (eq ▸ old))

/-- Intermediate result. Only members of the original graph still on the
birth face may have lost oddness. In the last step, protect b and discharge
all obligations by taking the next active face to be empty. -/
theorem finish (p : Arm k b G s F u) (tree : KTree k G) {c : Coloring (k+2)}
    (old : Ready G O s b c) (terminal : ∀ y ∈ u, y ∈ O → y = b) :
    ∃ d : Coloring (k+2), Ready F O [] b d ∧ ∀ y ∈ G.verts, d y = c y := by
  induction p generalizing c with
  | last fresh cl size hb =>
    exact advance tree fresh cl size hb old hb (fun y hy ho _ => terminal y hy ho)
  | more fresh cl size hb next tail ih =>
    obtain ⟨x, hx, out⟩ := exit_seat hb size tail.initial.2.1 tail.initial.1.nodup next
    obtain ⟨d, ready, fixed⟩ := advance tree fresh cl size hb old hx
      (fun y hy _ gone => out y hy gone)
    obtain ⟨f, done, same⟩ := ih (.step tree fresh cl size) ready terminal
    exact ⟨f, done, fun y hy => (same y (.tail _ hy)).trans (fixed y hy)⟩

/-- Reattach the pruned suffix. A vertex of the original graph on the
last face belonged to every birth face by retained. The hypothesis terminal
therefore says that their intersection contains just b. -/
theorem reattach (p : Arm k b G s F u) (tree : KTree k G) {c : Coloring (k+2)}
    (old : ProperOdd G c) (terminal : ∀ y ∈ u, y ∈ G.verts → y = b) :
    ∃ d : Coloring (k+2), ProperOdd F d ∧ (∀ y ∈ G.verts, d y = c y) ∧
      ∀ y ∈ F.verts, y ∉ G.verts → multiplicity F d y (d b) = 1 := by
  have ready : Ready G G.verts s b c :=
    ⟨fun _ h => h, old.1, fun y hy _ => old.2 y hy, fun _ hy no => (no hy).elim⟩
  obtain ⟨d, done, same⟩ := p.finish tree ready terminal
  exact ⟨d, ⟨done.proper, fun y hy => done.past y hy (by simp)⟩, same, done.witness⟩


private theorem single_counts (tree : KTree k G) (fresh : v ∉ G.verts)
    (cl : Clique G s) (size : s.length = k) (hb : b ∈ s)
    (p : Proper (attach G v s) c) :
    (∀ y ∈ G.verts, multiplicity (attach G v s) c y (c b) = multiplicity G c y (c b)) ∧
    multiplicity (attach G v s) c v (c b) = 1 := by
  have edge := (tree.new_neighbors fresh cl b).mpr hb
  constructor
  · intro y hy
    have h := tree.attach_count (s := s) (c := c) fresh (c v) hy (c b)
    have eq : (fun z => if z = v then c v else c z) = c := by
      funext z
      split <;> simp_all only
    rw [eq, if_neg (fun h => p edge h.2), Nat.add_zero] at h
    exact h
  apply (KTree.step tree fresh cl size).simple.count_unique edge
  intro z hz eq
  have mem := (tree.new_neighbors fresh cl z).mp hz
  exact Classical.byContradiction fun ne => p.restrict (cl.pair mem hb ne) eq

/-- On an arm with a common seat, every proper colouring of the final
graph already gives all new vertices the same unique-colour witness.
This does not require that b be the only seat surviving to the end. -/
theorem common_counts (p : Arm k b G s F u) (tree : KTree k G) (proper : Proper F c) :
    Proper G c ∧
    (∀ y ∈ G.verts, multiplicity F c y (c b) = multiplicity G c y (c b)) ∧
    ∀ y ∈ F.verts, y ∉ G.verts → multiplicity F c y (c b) = 1 := by
  induction p with
  | last fresh cl size hb =>
    obtain ⟨same, one⟩ := single_counts tree fresh cl size hb proper
    refine ⟨proper.restrict, same, ?_⟩
    intro y hy no
    exact ((List.mem_cons.mp hy).resolve_right no).symm ▸ one
  | @more G F v s t u fresh cl size hb _ _ ih =>
    obtain ⟨mid, same, one⟩ := ih (.step tree fresh cl size) proper
    obtain ⟨prev, born⟩ := single_counts tree fresh cl size hb mid
    refine ⟨mid.restrict, fun y hy => (same y (.tail _ hy)).trans (prev y hy), ?_⟩
    intro y hy ho
    by_cases yv : y = v
    · subst y
      exact (same v (.head _)).trans born
    exact one y hy (fun hm => (List.mem_cons.mp hm).elim yv ho)

end Arm

/-- A universal vertex witnesses every other vertex. Give one of its
neighbours the spare colour to provide the universal vertex's own witness. -/
theorem KTree.odd_universal (tree : KTree k G) (positive : 0 < k)
    (hb : b ∈ G.verts) (univ : ∀ x ∈ G.verts, x ≠ b → G.Adj b x) :
    OddColorable G (k+2) := by
  have large : k+1 ≤ G.verts.length := by
    clear hb univ
    induction tree with
    | base _ size => exact Nat.le_of_eq size.symm
    | step _ _ _ _ ih => exact Nat.le.step ih
  have exists_other : 0 < (G.verts.erase b).length := by
    rw [List.length_erase_of_mem hb]
    omega
  obtain ⟨y, member⟩ := List.exists_mem_of_length_pos exists_other
  obtain ⟨yb, hy⟩ := tree.simple.nodup.mem_erase_iff.mp member
  obtain ⟨c, cp⟩ := tree.canonical_exists
  let d : Coloring (k+2) := fun x => if x = y then Fin.last (k+1) else (c x).castSucc
  have unique (x : Nat) (eq : d x = d y) : x = y := by
    apply Classical.byContradiction
    intro ne
    have bad := congrArg Fin.val eq
    simp [d, ne] at bad
    exact (Nat.ne_of_lt (c x).isLt) bad
  have proper : Proper G d := by
    intro x z adj eq
    have ne := (tree.simple.ends adj).2.2
    by_cases xy : x = y
    · subst x
      exact ne (unique z eq.symm).symm
    by_cases zy : z = y
    · subst z
      exact ne (unique x eq)
    apply cp adj
    simpa [d, xy, zy, Fin.castSucc_inj] using eq
  refine ⟨d, proper, ?_⟩
  intro x hx
  by_cases xb : x = b
  · subst x
    exact tree.simple.oddAt_of_unique (univ y hy yb) (fun z _ => unique z)
  apply tree.simple.oddAt_of_unique (tree.simple.symm (univ x hx xb))
  intro z hz eq
  apply Classical.byContradiction
  intro ne
  exact proper (univ z (tree.simple.ends hz).2.1 ne) eq.symm


/-- The same attachment sequence without a prescribed common seat. -/
inductive Chain (k : Nat) : Graph → List Nat → Graph → List Nat → Prop
  | last {G : Graph} {v : Nat} {s : List Nat}
      (fresh : v ∉ G.verts) (cl : Clique G s) (size : s.length = k) :
      Chain k G s (attach G v s) s
  | more {G F : Graph} {v : Nat} {s t u : List Nat}
      (fresh : v ∉ G.verts) (cl : Clique G s) (size : s.length = k)
      (next : t ⊆ v :: s) (tail : Chain k (attach G v s) t F u) :
      Chain k G s F u

theorem Arm.grows (p : Arm k b G s F u) : G.verts.length < F.verts.length := by
  induction p with
  | last => exact Nat.lt_succ_self _
  | more _ _ _ _ _ _ ih => exact Nat.lt_trans (Nat.lt_succ_self _) ih

theorem Arm.includes (p : Arm k b G s F u) : G.verts ⊆ F.verts := by
  induction p with
  | last => exact fun _ h => .tail _ h
  | more _ _ _ _ _ _ ih => exact fun _ h => ih (.tail _ h)

namespace Chain

/-- Any old vertex seen on the last face actually occurs on every face. -/
theorem common (p : Chain k G s F u) (old : b ∈ G.verts) (final : b ∈ u) :
    Arm k b G s F u := by
  induction p with
  | last fresh cl size => exact .last fresh cl size final
  | more fresh cl size next _ ih =>
    have tail := ih (.tail _ old) final
    have mem := next tail.initial.2.2
    have hb := (List.mem_cons.mp mem).resolve_left (fun e => fresh (e ▸ old))
    exact .more fresh cl size hb next tail

/-- Walk forward to the first birth of a vertex on the last face. The
remaining nonempty suffix has exactly one surviving old vertex. -/
theorem peel (p : Chain k G s F u) (positive : 0 < k) (tree : KTree k G)
    (empty : ∀ x ∈ u, x ∉ G.verts) :
    ∃ B w t b, Chain k G s B w ∧ KTree k B ∧ Arm k b B t F u ∧
      ∀ y ∈ u, y ∈ B.verts → y = b := by
  induction p with
  | last _ cl size =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (show 0 < _ from size.symm ▸ positive)
    exact (empty x hx (cl.subset hx)).elim
  | @more G F v s t u fresh cl size next tail ih =>
    have step := KTree.step tree fresh cl size
    by_cases vu : v ∈ u
    · refine ⟨_, _, _, _, .last fresh cl size, step, tail.common (.head _) vu, ?_⟩
      intro y hy hm
      exact (List.mem_cons.mp hm).resolve_right (empty y hy)
    have none (x : Nat) (hx : x ∈ u) : x ∉ (attach G v s).verts := by
      intro m
      rcases List.mem_cons.mp m with xv | prev
      · exact vu (xv ▸ hx)
      exact empty x hx prev
    obtain ⟨B, w, t', b, head, bt, arm, endpt⟩ := ih step none
    exact ⟨B, w, t', b, .more fresh cl size next head, bt, arm, endpt⟩

/-- Iterated pruning and reverse reattachment. The retained part is nonempty.
Every proper odd colouring of it extends, pointwise unchanged on its vertices. -/
theorem reduce {F : Graph} {u : List Nat} (p : Chain k G s F u) (positive : 0 < k) (tree : KTree k G) :
    ∃ B w b, Arm k b G s B w ∧ KTree k B ∧ B.verts ⊆ F.verts ∧
      ∀ c : Coloring (k+2), ProperOdd B c →
        ∃ d : Coloring (k+2), ProperOdd F d ∧ ∀ y ∈ B.verts, d y = c y := by
  by_cases has : ∃ b ∈ u, b ∈ G.verts
  · obtain ⟨b, hu, hg⟩ := has
    have arm := p.common hg hu
    exact ⟨F, u, b, arm, arm.final_tree tree, fun _ h => h,
      fun c pc => ⟨c, pc, fun _ _ => rfl⟩⟩
  have none : ∀ x ∈ u, x ∉ G.verts := fun x hx hg => has ⟨x, hx, hg⟩
  obtain ⟨A, t, _, _, prefixChain, atree, tail, terminal⟩ := p.peel positive tree none
  have smaller := tail.grows
  obtain ⟨B, w, b, arm, bt, sub, extend⟩ := prefixChain.reduce positive tree
  refine ⟨B, w, b, arm, bt, fun _ h => tail.includes (sub h), ?_⟩
  intro c pc
  obtain ⟨a, pa, fixed⟩ := extend c pc
  obtain ⟨d, pd, same, _⟩ := tail.reattach atree pa terminal
  exact ⟨d, pd, fun y hy => (same y (sub hy)).trans (fixed y hy)⟩
termination_by F.verts.length
decreasing_by exact smaller

end Chain

/-- If b was universal before the arm, it remains universal. -/
theorem Arm.universal (p : Arm k b G s F u)
    (old : ∀ x ∈ G.verts, x ≠ b → G.Adj b x) :
    ∀ x ∈ F.verts, x ≠ b → F.Adj b x := by
  induction p with
  | last _ _ _ hb =>
    intro x hx ne
    rcases List.mem_cons.mp hx with e | hg
    · exact attach_adj.mpr (.inr (.inr ⟨e, hb⟩))
    exact attach_adj.mpr (.inl (old x hg ne))
  | more _ _ _ hb _ _ ih =>
    apply ih
    intro x hx ne
    rcases List.mem_cons.mp hx with e | hg
    · exact attach_adj.mpr (.inr (.inr ⟨e, hb⟩))
    exact attach_adj.mpr (.inl (old x hg ne))

/-- A full upper bound on a nonempty chain starting at one complete bag,
with no assumed common seat or parity conditions. -/
theorem Chain.odd_from_bag {bag : List Nat} (p : Chain k (complete bag) s F u)
    (positive : 0 < k) (nd : bag.Nodup) (size : bag.length = k+1) :
    OddColorable F (k+2) := by
  obtain ⟨B, _, b, arm, bt, _, extend⟩ := p.reduce positive (KTree.base nd size)
  have hb : b ∈ bag := arm.initial.1.subset arm.initial.2.2
  have univ : ∀ x ∈ bag, x ≠ b → (complete bag).Adj b x :=
    fun _ hx ne => complete_adj.mpr ⟨hb, hx, ne.symm⟩
  obtain ⟨c, pc⟩ := bt.odd_universal positive (arm.includes hb) (arm.universal univ)
  obtain ⟨d, pd, _⟩ := extend c pc
  exact ⟨d, pd⟩

end KTreeGraph
