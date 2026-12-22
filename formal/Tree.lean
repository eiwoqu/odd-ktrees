import Graph

/-!
Colouring a 1-tree by adding leaves.

Avoid the parent's colour and one colour of odd multiplicity at the parent.
This protects the witness already present, so no recolouring is necessary.
The same proof works on a k-face when 2k+1 colours are available. This gives
three colours for k = 1, and a weaker bound than k+2 for k > 1.
-/

namespace KTreeGraph

variable {G : Graph} {k n v : Nat} {s : List Nat} {c : Coloring n}

/-- A neighbour whose colour occurs nowhere else in the open neighbourhood
witnesses oddness. -/
theorem Simple.oddAt_of_unique (simpG : Simple G) {x y : Nat} (edge : G.Adj x y)
    (unique : ∀ z, G.Adj x z → c z = c y → z = y) : OddAt G c x := by
  refine ⟨c y, ?_⟩
  have count : multiplicity G c x (c y) = G.verts.count y := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro z _
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => unique z h.1 h.2, fun e => e.symm ▸ And.intro edge rfl⟩
  rw [count, simpG.nodup.count, if_pos (simpG.ends edge).2.1]

/-- Exact change in any old row on adjoining a vertex. -/
theorem KTree.attach_count (t : KTree k G) (fresh : v ∉ G.verts)
    (a : Fin n) {x : Nat} (hx : x ∈ G.verts) (i : Fin n) :
    multiplicity (attach G v s) (fun y => if y = v then a else c y) x i =
      multiplicity G c x i + if x ∈ s ∧ a = i then 1 else 0 := by
  have xv : x ≠ v := fun e => fresh (e ▸ hx)
  have no : ¬ G.Adj x v := fun h => fresh (t.simple.ends h).2.1
  unfold multiplicity
  change (v :: G.verts).countP _ = _
  rw [List.countP_cons]
  congr 1
  · apply List.countP_congr
    intro y hy
    have yv : y ≠ v := fun e => fresh (e ▸ hy)
    simp [attach, xv, yv]
  · change G.edge x v ≠ true at no
    simp [attach, xv, no]

/-- A local sufficient condition for extending an existing proper odd colouring.
The new colour must avoid the face and preserve one witness at each face vertex. -/
theorem KTree.protect_face (t : KTree k G) (positive : 0 < k)
    (fresh : v ∉ G.verts) (q : Clique G s) (size : s.length = k)
    (old : ProperOdd G c) {a : Fin n} (free : a ∉ s.map c)
    (protect : ∀ x ∈ s, ∃ i, multiplicity G c x i % 2 = 1 ∧ a ≠ i) :
    ProperOdd (attach G v s) (fun y => if y = v then a else c y) := by
  have proper := t.extend old.1 fresh q free
  refine ⟨proper, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (show 0 < s.length by omega)
    have next := KTree.step t fresh q size
    apply next.simple.oddAt_of_unique ((t.new_neighbors fresh q y).mpr hy)
    intro z hz eq
    have hz' := (t.new_neighbors fresh q z).mp hz
    apply Classical.byContradiction
    intro ne
    exact proper.restrict (q.pair hz' hy ne) eq
  · by_cases h : x ∈ s
    · obtain ⟨i, hi, ne⟩ := protect x h
      refine ⟨i, ?_⟩
      rw [t.attach_count fresh _ hx]
      simpa [ne] using hi
    · obtain ⟨i, hi⟩ := old.2 x hx
      refine ⟨i, ?_⟩
      rw [t.attach_count fresh _ hx]
      simpa [h] using hi

private theorem gap {l : List (Fin n)} (short : l.length < n) : ∃ a, a ∉ l := by
  apply Classical.byContradiction
  intro h
  have sub : List.finRange n ⊆ l := by
    intro a _
    exact Classical.byContradiction fun ha => h ⟨a, ha⟩
  have le := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange] at le
  omega

private theorem initial_odd (positive : 0 < k) (room : k+1 ≤ n)
    (nd : s.Nodup) (size : s.length = k+1) : OddColorable (complete s) n := by
  have tree := KTree.base nd size
  obtain ⟨d, p⟩ := tree.canonical_exists
  let c : Coloring n := fun x => ⟨(d x).val, Nat.lt_of_lt_of_le (d x).isLt room⟩
  have cp : Proper (complete s) c := by
    intro x y h eq
    have e := congrArg Fin.val eq
    exact p h (Fin.ext e)
  refine ⟨c, cp, ?_⟩
  intro x hx
  have other : ∃ y ∈ s, x ≠ y := by
    apply Classical.byContradiction
    intro h
    have sub : s ⊆ [x] := by
      intro y hy
      have eq : x = y := Classical.byContradiction fun ne => h ⟨y, hy, ne⟩
      simp [eq]
    have le := nd.length_le_of_subset sub
    simp only [List.length_cons, List.length_nil] at le
    omega
  obtain ⟨y, hy, ne⟩ := other
  apply tree.simple.oddAt_of_unique (complete_adj.mpr ⟨hx, hy, ne⟩)
  intro z hz eq
  apply Classical.byContradiction
  intro ne'
  exact cp (complete_adj.mpr ⟨(complete_adj.mp hz).2.1, hy, ne'⟩) eq

/-- At most k face colours and k witnesses are forbidden. -/
theorem KTree.odd_of_room (t : KTree k G) (positive : 0 < k) (room : 2*k < n) :
    OddColorable G n := by
  induction t with
  | base nd size => exact initial_odd positive (by omega) nd size
  | @step G v s prev fresh q size ih =>
    obtain ⟨c, old⟩ := ih
    let w : Coloring n := fun x =>
      if h : x ∈ s then Classical.choose (old.2 x (q.subset h)) else c x
    obtain ⟨a, ha⟩ := gap (l := s.map c ++ s.map w) (by
      simp only [List.length_append, List.length_map, size]
      omega)
    have free : a ∉ s.map c := fun h => ha (List.mem_append.mpr (.inl h))
    refine ⟨_, prev.protect_face positive fresh q size old free ?_⟩
    intro x hx
    refine ⟨w x, ?_, ?_⟩
    · simp only [w, dif_pos hx]
      exact Classical.choose_spec (old.2 x (q.subset hx))
    · intro e
      exact ha (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, hx, e.symm⟩)))

/-- All finite 1-trees, with no restriction on order, degrees or depth. -/
theorem KTree.odd_three (t : KTree 1 G) : OddColorable G 3 :=
  t.odd_of_room (by decide) (by decide)

end KTreeGraph
