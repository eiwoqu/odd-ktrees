import Graph
import Blockers

/-!
Real open-neighbourhood counts and the blocking permutation.

The domain R may be any region. A global replacement with target h is
proper if no vertex in R has a neighbour of colour h. In the applications
h is missing both in the region and on its attachment clique.
-/
namespace KTreeGraph.Separator

open Blockers
variable {n : Nat} {G : Graph} {c : Coloring n} {v : Nat} {R : Nat → Bool}

def parity (vs : List Nat) (p : Nat → Bool) : Bool :=
  decide (vs.countP p % 2 = 1)

theorem parity_cons (a : Nat) (L : List Nat) (p : Nat → Bool) :
    parity (a :: L) p = (p a ^^ parity L p) := by
  unfold parity
  rw [List.countP_cons]
  cases p a <;> simp
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem parity_xor (L : List Nat) (p q : Nat → Bool) :
    parity L (fun u => p u ^^ q u) = (parity L p ^^ parity L q) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [parity_cons, ih, parity_cons, parity_cons, Bool.xor_assoc,
      Bool.xor_left_comm (q a), Bool.xor_assoc]

theorem parity_of_false {vs : List Nat} {p : Nat → Bool}
    (h : ∀ u ∈ vs, p u ≠ true) : parity vs p = false := by
  simp [parity, List.countP_eq_zero.mpr h]

def row (G : Graph) (c : Coloring n) (v : Nat) : Row := fun i =>
  parity G.verts fun u => G.edge v u && decide ((c u).val = i)

def region (G : Graph) (c : Coloring n) (R : Nat → Bool) (v : Nat) : Row := fun i =>
  parity G.verts fun u => R u && G.edge v u && decide ((c u).val = i)

theorem row_at (G : Graph) (c : Coloring n) (v : Nat) (i : Fin n) :
    row G c v i.val = true ↔ multiplicity G c v i % 2 = 1 := by
  have eq (a b : Fin n) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [row, parity, multiplicity, Fin.val_inj, eq]

theorem odd_iff : OddAt G c v ↔ row G c v ≠ zero := by
  constructor
  · rintro ⟨i, hi⟩
    exact witnessed ((row_at G c v i).mpr hi)
  intro nz
  apply Classical.byContradiction
  intro none
  apply nz
  funext i
  by_cases h : i < n
  · have hi := (row_at G c v ⟨i,h⟩).mp
    exact Bool.eq_false_iff.mpr fun eq => none ⟨⟨i,h⟩, hi eq⟩
  apply parity_of_false
  intro u _
  have ne : (c u).val ≠ i := fun he => h (he ▸ (c u).isLt)
  simp [ne]

theorem own_false (p : Proper G c) (v : Nat) : row G c v (c v).val = false := by
  apply parity_of_false
  intro u _
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj] at h
  exact p (x := v) (y := u) h.1 h.2.symm

theorem region_own_false (p : Proper G c) (R : Nat → Bool) (v : Nat) :
    region G c R v (c v).val = false := by
  apply parity_of_false
  intro u _
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj] at h
  exact p (x := v) (y := u) h.1.2 h.2.symm

def replace (c : Coloring n) (R : Nat → Bool) (x : Nat) (h : Fin n) : Coloring n :=
  fun u => if R u = true ∧ (c u).val = x then h else c u

theorem outside {u x : Nat} {h : Fin n} (out : R u = false) :
    replace c R x h u = c u := by simp [replace, out]

theorem omitted {u x : Nat} {h : Fin n} (inside : R u = true) (ne : h.val ≠ x) :
    (replace c R x h u).val ≠ x := by
  unfold replace
  split <;> simp_all

def Clear (G : Graph) (c : Coloring n) (R : Nat → Bool) (h : Fin n) : Prop :=
  ∀ ⦃u w⦄, R u = true → G.Adj u w → c w ≠ h

theorem proper_replace (s : Simple G) (p : Proper G c) {h : Fin n}
    (clear : Clear G c R h) (x : Nat) : Proper G (replace c R x h) := by
  intro u w e
  unfold replace
  split <;> rename_i a
  · split <;> rename_i b
    · exact (p e (Fin.ext (a.2.trans b.2.symm))).elim
    · exact (clear a.1 e).symm
  · split <;> rename_i b
    · exact clear b.1 (s.symm e)
    · exact p e

private theorem indicator (R e : Bool) (t x h i : Nat) :
    (e && decide ((if R = true ∧ t = x then h else t) = i)) =
      ((e && decide (t = i)) ^^ ((R && e && decide (t = x)) && pair h x i)) := by
  by_cases tx : t = x
  · subst t
    cases R <;> cases e <;> simp [pair, eq_comm (a := i)]
    cases decide (x = i) <;> simp
  · simp [tx]

/-- Every coordinate, including the two changed coordinates and the
possible case h = x. No independence or nonzero hypothesis is needed. -/
theorem replacement_row (G : Graph) (c : Coloring n) (R : Nat → Bool)
    (x : Nat) (h : Fin n) (v : Nat) :
    row G (replace c R x h) v =
    change (row G c v) h.val x (region G c R v x) := by
  funext i
  have key (u : Nat) :
      (G.edge v u && decide ((replace c R x h u).val = i)) =
      ((G.edge v u && decide ((c u).val = i)) ^^
        ((R u && G.edge v u && decide ((c u).val = x)) && pair h.val x i)) := by
    unfold replace
    rw [apply_ite Fin.val]
    exact indicator _ _ _ _ _ _
  unfold row
  rw [funext key]
  rw [parity_xor]
  cases hi : pair h.val x i
  · have nul : parity G.verts (fun _ => false) = false :=
      parity_of_false fun _ _ => by decide
    cases hd : region G c R v x <;> simp [change, hi, nul]
  · cases hd : region G c R v x <;> simp [region] at hd <;> simp [change, hd, hi]
/-- On an actual clique, if every wholesale recolouring destroys oddness
at some member, then each member has a distinct, uniquely vetoed colour.
The first argument of Matching is a list of vertex names, the second is
the list of colours on those vertices. -/
theorem blocked_clique {T : List Nat} {h : Fin n}
    (face : Clique G T) (p : Proper G c)
    (absent : ∀ v ∈ T, c v ≠ h)
    (good : ∀ v ∈ T, OddAt G c v)
    (failed : ∀ u ∈ T, ∃ v ∈ T, ¬OddAt G (replace c R (c u).val h) v) :
    ∃ π f, Matching T (T.map fun u => (c u).val) π f ∧ ∀ v ∈ T,
      π v ≠ (c v).val ∧ row G c v = pair h.val (π v) ∧
      region G c R v (π v) = true := by
  let X := T.map fun u => (c u).val
  have nd : X.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ face.nodup
    intro a b ha hb ne he
    exact p (face.pair ha hb ne) (Fin.ext he)
  have bl : Blocked T X (row G c) (region G c R) h.val := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, fail⟩ := failed u hu
    refine ⟨v, hv, ?_⟩
    rw [← replacement_row]
    exact Classical.byContradiction fun nonzero => fail (odd_iff.mpr nonzero)
  obtain ⟨π, f, mat, g⟩ := blocker_matching (V := T) nd (by simp [X])
    (fun v hv => odd_iff.mp (good v hv)) bl
  refine ⟨π, f, mat, fun v hv => ⟨?_, (g v hv).2, (g v hv).1⟩⟩
  intro e
  have ne : (c v).val ≠ h.val := fun hh => absent v hv (Fin.ext hh)
  have bad := own_false p v
  rw [(g v hv).2, e, pair_last ne] at bad
  contradiction

/-- The simple first exit in §6 is a theorem on the graph itself.
One good choice exists before the separate next-branch test. -/
theorem eligible_clique {M : List Nat} {h : Fin n} {q : Nat}
    (s : Simple G) (bag : Clique G M) (p : Proper G c)
    (absent : ∀ v ∈ M, c v ≠ h) (clear : Clear G c R h)
    (hq : q ∈ M) (clean : ∀ u, G.Adj q u → c u ≠ h)
    (good : ∀ v ∈ M, OddAt G c v) :
    ∃ a ∈ M, let d := replace c R (c a).val h
             Proper G d ∧ (∀ v ∈ M, OddAt G d v) ∧
             (∀ u, R u = true → d u ≠ c a) ∧
             (∀ u, R u = false → d u = c u) := by
  have ex : ∃ a ∈ M, ∀ v ∈ M, OddAt G (replace c R (c a).val h) v := by
    apply Classical.byContradiction
    intro bad
    have failed (a : Nat) (ha : a ∈ M) :
        ∃ v ∈ M, ¬ OddAt G (replace c R (c a).val h) v := by
      apply Classical.byContradiction
      intro none
      exact bad ⟨a, ha, fun v hv =>
        Classical.byContradiction fun ng => none ⟨v, hv, ng⟩⟩
    obtain ⟨π, f, mat, eq⟩ := blocked_clique bag p absent good failed
    have ah : h.val ≠ π q := by
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (mat.image q hq)
      exact fun e => absent a ha (Fin.ext (he.trans e.symm))
    have no : row G c q h.val = false := by
      apply parity_of_false
      intro u _ hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj] at hu
      exact clean u hu.1 hu.2
    rw [(eq q hq).2.1, pair_first ah] at no
    contradiction
  obtain ⟨a, ha, ga⟩ := ex
  refine ⟨a, ha, proper_replace s p clear _, ga, ?_, fun _ hh => outside hh⟩
  intro u hu he
  have ne : h.val ≠ (c a).val := fun e => absent a ha (Fin.ext e.symm)
  exact omitted (c := c) hu ne (congrArg Fin.val he)

end KTreeGraph.Separator
