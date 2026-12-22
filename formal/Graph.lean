import Std

/-!
Finite k-trees and the canonical colouring test in §9.1.

Vertices have arbitrary natural-number names. A colouring is a total function for
convenience, but only its values on the listed vertices matter. A construction
witness fixes neither the colours nor any parity data. No upper bound on the odd
chromatic number is assumed in the canonical test. The theorem next_optimal_iff
has a separate upper-bound input.
-/

namespace KTreeGraph

structure Graph where
  verts : List Nat
  edge : Nat → Nat → Bool

def Graph.Adj (G : Graph) (x y : Nat) : Prop := G.edge x y = true

def complete (s : List Nat) : Graph :=
  ⟨s, fun x y => decide (x ∈ s ∧ y ∈ s ∧ x ≠ y)⟩

def attach (G : Graph) (v : Nat) (s : List Nat) : Graph :=
  ⟨v :: G.verts, fun x y =>
    G.edge x y || decide (x = v ∧ y ∈ s) || decide (y = v ∧ x ∈ s)⟩

@[simp] theorem complete_adj {s : List Nat} {x y : Nat} :
    (complete s).Adj x y ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y := by
  simp [complete, Graph.Adj]

@[simp] theorem attach_adj {G : Graph} {v : Nat} {s : List Nat} {x y : Nat} :
    (attach G v s).Adj x y ↔ G.Adj x y ∨ (x = v ∧ y ∈ s) ∨ (y = v ∧ x ∈ s) := by
  simp [attach, Graph.Adj, or_assoc]

structure Clique (G : Graph) (s : List Nat) : Prop where
  nodup : s.Nodup
  subset : s ⊆ G.verts
  pair : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ≠ y → G.Adj x y

inductive KTree (k : Nat) : Graph → Prop
  | base {s : List Nat} (nd : s.Nodup) (size : s.length = k+1) :
      KTree k (complete s)
  | step {G : Graph} {v : Nat} {s : List Nat} (prev : KTree k G)
      (fresh : v ∉ G.verts) (face : Clique G s) (size : s.length = k) :
      KTree k (attach G v s)

structure Simple (G : Graph) : Prop where
  nodup : G.verts.Nodup
  ends : ∀ ⦃x y⦄, G.Adj x y → x ∈ G.verts ∧ y ∈ G.verts ∧ x ≠ y
  symm : ∀ ⦃x y⦄, G.Adj x y → G.Adj y x

variable {k n : Nat} {G : Graph} {s : List Nat} {v : Nat}

theorem KTree.simple (t : KTree k G) : Simple G := by
  induction t with
  | base nd _ =>
    refine ⟨nd, fun _ _ h => complete_adj.mp h, ?_⟩
    intro x y h
    obtain ⟨hx, hy, hne⟩ := complete_adj.mp h
    exact complete_adj.mpr ⟨hy, hx, Ne.symm hne⟩
  | @step G v s _ fresh face _ ih =>
    have ne : ∀ x ∈ s, x ≠ v := by
      intro x hx e
      exact fresh (e ▸ face.subset hx)
    refine ⟨List.nodup_cons.mpr ⟨fresh, ih.nodup⟩, ?_, ?_⟩
    · intro x y h
      change x ∈ v :: G.verts ∧ y ∈ v :: G.verts ∧ x ≠ y
      rcases attach_adj.mp h with h | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · obtain ⟨hx, hy, hne⟩ := ih.ends h
        exact ⟨.tail _ hx, .tail _ hy, hne⟩
      · exact ⟨.head _, .tail _ (face.subset hy), Ne.symm (ne _ hy)⟩
      · exact ⟨.tail _ (face.subset hx), .head _, ne _ hx⟩
    · intro x y h
      apply attach_adj.mpr
      rcases attach_adj.mp h with h | h | h
      · exact .inl (ih.symm h)
      · exact .inr (.inr h)
      · exact .inr (.inl h)

theorem KTree.new_neighbors (t : KTree k G) (fresh : v ∉ G.verts)
    (face : Clique G s) (x : Nat) : (attach G v s).Adj v x ↔ x ∈ s := by
  rw [attach_adj]
  exact ⟨fun h => h.elim (fun e => (fresh (t.simple.ends e).1).elim)
    (fun h' => h'.elim And.right (fun h'' => (fresh (face.subset h''.2)).elim)),
    fun hx => .inr (.inl ⟨rfl, hx⟩)⟩

abbrev Coloring (n : Nat) := Nat → Fin n

def Proper (G : Graph) (c : Coloring n) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

/-- On a k-tree this counts each open neighbour of colour i exactly once,
by KTree.simple. -/
def multiplicity (G : Graph) (c : Coloring n) (x : Nat) (i : Fin n) : Nat :=
  G.verts.countP fun y => G.edge x y && (c y == i)

def OddAt (G : Graph) (c : Coloring n) (x : Nat) : Prop :=
  ∃ i, multiplicity G c x i % 2 = 1

def AllOdd (G : Graph) (c : Coloring n) : Prop :=
  ∀ x ∈ G.verts, OddAt G c x

def ProperOdd (G : Graph) (c : Coloring n) : Prop := Proper G c ∧ AllOdd G c

def OddColorable (G : Graph) (n : Nat) : Prop := ∃ c : Coloring n, ProperOdd G c

def Optimal (G : Graph) (n : Nat) : Prop :=
  OddColorable G n ∧ ∀ m, OddColorable G m → n ≤ m

theorem Proper.restrict {c : Coloring n} (p : Proper (attach G v s) c) : Proper G c :=
  fun _ _ h => p (attach_adj.mpr (.inl h))

theorem Proper.missing {c : Coloring n} (p : Proper (attach G v s) c) :
    c v ∉ s.map c := by
  intro h
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  exact p (attach_adj.mpr (.inr (.inl ⟨rfl, hx⟩))) he.symm

theorem Clique.colors {c : Coloring n} (q : Clique G s) (p : Proper G c) :
    (s.map c).Nodup := by
  apply List.pairwise_map.mpr
  exact q.nodup.imp_of_mem fun hx hy hne => p (q.pair hx hy hne)

theorem complete_clique (nd : s.Nodup) : Clique (complete s) s :=
  ⟨nd, fun _ h => h, fun _ _ hx hy hne => complete_adj.mpr ⟨hx, hy, hne⟩⟩

private theorem palette_bound {l : List (Fin n)} (nd : l.Nodup) : l.length ≤ n := by
  have h := nd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simpa using h

private theorem palette_full {l : List (Fin n)} (nd : l.Nodup) (sz : l.length = n)
    (i : Fin n) : i ∈ l := by
  apply Classical.byContradiction
  intro hi
  have h := palette_bound (List.nodup_cons.mpr ⟨hi, nd⟩)
  simp [sz] at h
  omega

private theorem palette_gap {l : List (Fin n)} (sz : l.length < n) : ∃ i, i ∉ l := by
  apply Classical.byContradiction
  intro h
  have sub : List.finRange n ⊆ l := by
    intro x _
    exact Classical.byContradiction fun hx => h ⟨x, hx⟩
  have le := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange] at le
  omega

theorem KTree.lower {c : Coloring n} (t : KTree k G) (p : Proper G c) : k+1 ≤ n := by
  induction t with
  | base nd sz =>
    have h := palette_bound ((complete_clique nd).colors p)
    simpa [sz] using h
  | step _ _ _ _ ih => exact ih p.restrict

theorem KTree.onto {c : Coloring (k+1)} (t : KTree k G) (p : Proper G c) (i : Fin (k+1)) :
    ∃ x ∈ G.verts, c x = i := by
  induction t with
  | base nd sz =>
    exact List.mem_map.mp (palette_full ((complete_clique nd).colors p) (by simp [sz]) i)
  | step _ _ _ _ ih =>
    obtain ⟨x, hx, he⟩ := ih p.restrict
    exact ⟨x, .tail _ hx, he⟩

private theorem base_exists (sz : s.length = k+1) :
    ∃ c : Coloring (k+1), Proper (complete s) c := by
  let c : Coloring (k+1) := fun x =>
    if hx : x ∈ s then ⟨s.idxOf x, sz ▸ List.idxOf_lt_length_of_mem hx⟩ else 0
  refine ⟨c, ?_⟩
  intro x y h e
  obtain ⟨hx, hy, ne⟩ := complete_adj.mp h
  have hi : s.idxOf x = s.idxOf y := by
    simpa [c, hx, hy] using congrArg Fin.val e
  have gx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have gy := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  apply ne
  exact gx.symm.trans ((congrArg s.get (Fin.ext hi)).trans gy)

theorem KTree.extend {c : Coloring n} (t : KTree k G) (p : Proper G c)
    (fresh : v ∉ G.verts) (q : Clique G s) {i : Fin n} (miss : i ∉ s.map c) :
    Proper (attach G v s) (fun x => if x = v then i else c x) := by
  have old : ∀ x ∈ G.verts, x ≠ v := fun _ hx e => fresh (e ▸ hx)
  have diff : ∀ x ∈ s, c x ≠ i := fun x hx e => miss (List.mem_map.mpr ⟨x, hx, e⟩)
  intro x y h
  rcases attach_adj.mp h with h | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · obtain ⟨hx, hy, _⟩ := t.simple.ends h
    simpa [old _ hx, old _ hy] using p h
  · simpa [old _ (q.subset hy)] using Ne.symm (diff _ hy)
  · simpa [old _ (q.subset hx)] using diff _ hx

theorem KTree.canonical_exists (t : KTree k G) : ∃ c : Coloring (k+1), Proper G c := by
  induction t with
  | base _ sz => exact base_exists sz
  | @step G v s prev fresh q sz ih =>
    obtain ⟨c, p⟩ := ih
    obtain ⟨i, miss⟩ := palette_gap (l := s.map c) (by simp [sz])
    exact ⟨_, prev.extend p fresh q miss⟩

/-- A proper colouring on a k-face leaves exactly one colour available. -/
theorem Clique.forced {c : Coloring (k+1)} (q : Clique G s) (sz : s.length = k)
    (p : Proper G c) {i j : Fin (k+1)} (hi : i ∉ s.map c) (hj : j ∉ s.map c) :
    i = j := by
  have h := palette_full (List.nodup_cons.mpr ⟨hj, q.colors p⟩) (by simp [sz]) i
  exact (List.mem_cons.mp h).resolve_right hi

/-- A permutation is explicitly both injective and surjective. -/
def Renames (G : Graph) (c d : Coloring n) (σ : Fin n → Fin n) : Prop :=
  Function.Injective σ ∧ Function.Surjective σ ∧ ∀ x ∈ G.verts, σ (c x) = d x

private theorem base_renames {c d : Coloring (k+1)} (nd : s.Nodup)
    (sz : s.length = k+1) (p : Proper (complete s) c) (r : Proper (complete s) d) :
    ∃ σ, Renames (complete s) c d σ := by
  have t := KTree.base nd sz
  let rep : Fin (k+1) → Nat := fun i => Classical.choose (t.onto p i)
  have spec : ∀ i, rep i ∈ s ∧ c (rep i) = i :=
    fun i => Classical.choose_spec (t.onto p i)
  have rep_eq : ∀ x ∈ s, rep (c x) = x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    exact p (complete_adj.mpr ⟨(spec _).1, hx, h⟩) (spec _).2
  refine ⟨fun i => d (rep i), ?_, ?_, ?_⟩
  · intro i j e
    have eq : rep i = rep j := by
      apply Classical.byContradiction
      intro ne
      exact r (complete_adj.mpr ⟨(spec i).1, (spec j).1, ne⟩) e
    exact (spec i).2.symm.trans ((congrArg c eq).trans (spec j).2)
  · intro i
    obtain ⟨x, hx, he⟩ := t.onto r i
    exact ⟨c x, (congrArg d (rep_eq x hx)).trans he⟩
  · intro x hx
    exact congrArg d (rep_eq x hx)

/-- The same permutation that aligns the old vertices also aligns the new one. -/
theorem KTree.canonical_renaming {c d : Coloring (k+1)} (t : KTree k G)
    (p : Proper G c) (r : Proper G d) : ∃ σ, Renames G c d σ := by
  induction t with
  | base nd sz => exact base_renames nd sz p r
  | @step G v s _ _ q sz ih =>
    obtain ⟨σ, inj, sur, old⟩ := ih p.restrict r.restrict
    refine ⟨σ, inj, sur, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · apply q.forced sz r.restrict _ r.missing
      intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      have eq := inj ((old y (q.subset hy)).trans he)
      exact p.missing (List.mem_map.mpr ⟨y, hy, eq⟩)
    · exact old x hx

theorem KTree.renaming_unique {c d : Coloring (k+1)} {σ τ : Fin (k+1) → Fin (k+1)}
    (t : KTree k G) (p : Proper G c) (a : Renames G c d σ) (b : Renames G c d τ) :
    σ = τ := by
  funext i
  obtain ⟨x, hx, rfl⟩ := t.onto p i
  exact (a.2.2 x hx).trans (b.2.2 x hx).symm

theorem Renames.count {c d : Coloring n} {σ : Fin n → Fin n}
    (a : Renames G c d σ) (x : Nat) (i : Fin n) :
    multiplicity G c x i = multiplicity G d x (σ i) := by
  apply List.countP_congr
  intro y hy
  simp only [Bool.and_eq_true, beq_iff_eq, ← a.2.2 y hy]
  exact and_congr_right fun _ => ⟨congrArg σ, fun h => a.1 h⟩

theorem Renames.oddAt {c d : Coloring n} {σ : Fin n → Fin n}
    (a : Renames G c d σ) (x : Nat) : OddAt G c x ↔ OddAt G d x := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨σ i, by rwa [← a.count x i]⟩
  · rintro ⟨j, h⟩
    obtain ⟨i, rfl⟩ := a.2.1 j
    exact ⟨i, by rwa [a.count x i]⟩

theorem KTree.canonical_oddAt {c d : Coloring (k+1)} (t : KTree k G)
    (p : Proper G c) (r : Proper G d) (x : Nat) : OddAt G c x ↔ OddAt G d x := by
  obtain ⟨_, a⟩ := t.canonical_renaming p r
  exact a.oddAt x

theorem KTree.canonical_test {c : Coloring (k+1)} (t : KTree k G) (p : Proper G c) :
    OddColorable G (k+1) ↔ AllOdd G c := by
  constructor
  · rintro ⟨d, r, h⟩ x hx
    exact (t.canonical_oddAt r p x).mp (h x hx)
  · exact fun h => ⟨c, p, h⟩

theorem KTree.optimal_iff {c : Coloring (k+1)} (t : KTree k G) (p : Proper G c) :
    Optimal G (k+1) ↔ AllOdd G c :=
  ⟨fun h => (t.canonical_test p).mp h.1,
   fun h => ⟨⟨c, p, h⟩, fun _ ⟨_, r, _⟩ => t.lower r⟩⟩

theorem KTree.failed_test_lower {c : Coloring (k+1)} (t : KTree k G) (p : Proper G c)
    (bad : ¬ AllOdd G c) {m : Nat} (h : OddColorable G m) : k+2 ≤ m := by
  have ne : m ≠ k+1 := fun e => bad ((t.canonical_test p).mp (e ▸ h))
  obtain ⟨_, r, _⟩ := h
  have le := t.lower r
  omega

/-- The second case of §9.1 needs the main existence theorem as a separate input. -/
theorem KTree.next_optimal_iff {c : Coloring (k+1)} (t : KTree k G) (p : Proper G c)
    (upper : OddColorable G (k+2)) : Optimal G (k+2) ↔ ¬ AllOdd G c := by
  constructor
  · intro best h
    have le := best.2 _ ((t.canonical_test p).mpr h)
    omega
  · exact fun bad => ⟨upper, fun _ h => t.failed_test_lower p bad h⟩

end KTreeGraph

/-! The sharpness example from the opening of the paper. The initial bag is
0,...,k with distinguished vertex k. For x < k add a copy k+1+x on the face
obtained by removing x from that initial bag. -/

namespace KTreeGraph.Sharp

def copy (k x : Nat) := k+1+x

def build (k : Nat) : List Nat → Graph
  | [] => complete (List.range (k+1))
  | x :: xs => attach (build k xs) (copy k x) ((List.range (k+1)).erase x)

def exampleGraph (k : Nat) := build k (List.range k)

variable {k : Nat} {xs : List Nat}

private theorem vertices (k : Nat) (xs : List Nat) :
    (build k xs).verts = xs.map (copy k) ++ List.range (k+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [build, attach, ih]

private theorem bag (k : Nat) (xs : List Nat) :
    Clique (build k xs) (List.range (k+1)) := by
  induction xs with
  | nil => exact complete_clique List.nodup_range
  | cons x xs ih =>
    exact ⟨List.nodup_range, fun _ h => .tail _ (ih.subset h),
      fun _ _ ha hb ne => attach_adj.mpr (.inl (ih.pair ha hb ne))⟩

private theorem face (k x : Nat) (xs : List Nat) :
    Clique (build k xs) ((List.range (k+1)).erase x) :=
  ⟨List.nodup_range.erase x, fun _ h => (bag k xs).subset (List.mem_of_mem_erase h),
    fun _ _ ha hb ne => (bag k xs).pair (List.mem_of_mem_erase ha)
      (List.mem_of_mem_erase hb) ne⟩

private theorem face_size {x : Nat} (h : x ∈ List.range k) :
    ((List.range (k+1)).erase x).length = k := by
  have hx := List.mem_range.mp h
  rw [List.length_erase_of_mem (List.mem_range.mpr (Nat.lt_succ_of_lt hx))]
  simp

private theorem tree_aux (nd : xs.Nodup) (sub : xs ⊆ List.range k) :
    KTree k (build k xs) := by
  induction xs with
  | nil => exact KTree.base List.nodup_range (by simp)
  | cons x xs ih =>
    obtain ⟨notmem, nd'⟩ := List.nodup_cons.mp nd
    have prev := ih nd' (fun _ h => sub (.tail _ h))
    refine KTree.step prev ?_ (face k x xs) (face_size (sub (.head _)))
    rw [vertices]
    intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      exact notmem (Nat.add_left_cancel e ▸ hy)
    · have bad := List.mem_range.mp h
      unfold copy at bad
      omega

theorem tree (k : Nat) : KTree k (exampleGraph k) :=
  tree_aux List.nodup_range (fun _ h => h)

private theorem clone_color {c : Coloring (k+1)} (sub : xs ⊆ List.range k)
    (p : Proper (build k xs) c) : ∀ x ∈ xs, c (copy k x) = c x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have hy := sub (.head _)
      have hy' := List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hy))
      apply (face k y xs).forced (face_size hy) p.restrict p.missing
      intro h
      obtain ⟨z, hz, he⟩ := List.mem_map.mp h
      obtain ⟨ne, hz'⟩ := List.nodup_range.mem_erase_iff.mp hz
      exact p.restrict ((bag k xs).pair hz' hy' ne) he
    · exact ih (fun _ h => sub (.tail _ h)) p.restrict y hy

private theorem center_copy (sub : xs ⊆ List.range k) :
    ∀ x ∈ xs, (build k xs).Adj k (copy k x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have lt := List.mem_range.mp (sub (.head _))
      exact attach_adj.mpr (.inr (.inr ⟨rfl,
        List.nodup_range.mem_erase_iff.mpr ⟨by omega, List.mem_range.mpr (by omega)⟩⟩))
    · exact attach_adj.mpr (.inl (ih (fun _ h => sub (.tail _ h)) y hy))

theorem center_count {c : Coloring (k+1)} (p : Proper (exampleGraph k) c) (i : Fin (k+1)) :
    multiplicity (exampleGraph k) c k i =
      2 * (List.range k).countP (fun x => c x == i) := by
  let f := fun y => (exampleGraph k).edge k y && (c y == i)
  have hcopy : ((List.range k).map (copy k)).countP f =
      (List.range k).countP (fun x => c x == i) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro x hx
    have adj : (exampleGraph k).edge k (copy k x) = true :=
      center_copy (fun _ h => h) x hx
    have eq := clone_color (xs := List.range k) (fun _ h => h) p x hx
    simp [Function.comp, f, adj, eq]
  have hbag : (List.range k).countP f = (List.range k).countP (fun x => c x == i) := by
    apply List.countP_congr
    intro x hx
    have lt := List.mem_range.mp hx
    have adj : (exampleGraph k).edge k x = true :=
      (bag k (List.range k)).pair (List.mem_range.mpr (by omega))
        (List.mem_range.mpr (by omega)) (by omega)
    simp [f, adj]
  have loop : (exampleGraph k).edge k k ≠ true :=
    fun h => ((tree k).simple.ends h).2.2 rfl
  have zero : [k].countP f = 0 := by simp [f, loop]
  change (build k (List.range k)).verts.countP f = _
  rw [vertices, List.countP_append, hcopy, List.range_succ, List.countP_append, hbag, zero]
  omega

theorem lower (k m : Nat) (h : OddColorable (exampleGraph k) m) : k+2 ≤ m := by
  obtain ⟨c, p⟩ := (tree k).canonical_exists
  apply (tree k).failed_test_lower p _ h
  intro good
  have mem : k ∈ (exampleGraph k).verts :=
    (bag k (List.range k)).subset (List.mem_range.mpr (by omega))
  obtain ⟨i, hi⟩ := good k mem
  rw [center_count p] at hi
  omega

end KTreeGraph.Sharp
