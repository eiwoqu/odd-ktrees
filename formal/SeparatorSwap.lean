import Composition
import Local

/-!
Separator transpositions in §§4 and 7.

The inside of a zone is the side open for further changes. The exterior
consists of the parent side and the fixed separator. A temporary swap acts
only on the parent side off the separator. Its two colours are absent from
the separator. After a local repair a global swap restores the exterior.

No assumptions on the parity rows at the separator are made here. Those
rows can change, so the recursive result must establish their goodness.
-/

namespace KTreeGraph.SeparatorSwap

open KTreeGraph.Composition KTreeGraph.LocalRepair KTreeGraph.Separator

variable {G : Graph} {n : Nat} {c d : Coloring n} {Z : Zone G}
  {x h : Fin n} {v : Nat} {σ : Fin n → Fin n}

def rename (σ : Fin n → Fin n) (c : Coloring n) : Coloring n :=
  fun v => σ (c v)

theorem renames (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (G : Graph) (c : Coloring n) : Renames G c (rename σ c) σ :=
  ⟨inj, sur, fun _ _ => rfl⟩

theorem proper_rename (inj : Function.Injective σ) :
    Proper G (rename σ c) ↔ Proper G c :=
  ⟨fun p _ _ e a => p e (congrArg σ a), fun p _ _ e a => p e (inj a)⟩

theorem rename_replace (inj : Function.Injective σ) (c : Coloring n)
    (R : Nat → Bool) (a b : Fin n) :
    replace (rename σ c) R (σ a).val (σ b) = rename σ (replace c R a.val b) := by
  funext u
  have eq : σ (c u) = σ a ↔ c u = a := ⟨fun e => inj e, congrArg σ⟩
  simp only [rename, replace, Fin.val_inj, eq]
  split <;> rfl

/-- The full exceptional-input test, including every failed trial, is
equivariant under any global permutation of the palette. -/
theorem exceptional_iff (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (Z : Zone G) (c : Coloring n) (h : Fin n) :
    exceptional Z (rename σ c) (σ h) ↔ exceptional Z c h := by
  have away : ∀ u, rename σ c u ≠ σ h ↔ c u ≠ h :=
    fun _ => ⟨fun p e => p (congrArg σ e), fun p e => p (inj e)⟩
  have odd : ∀ (e : Coloring n) (u : Nat), OddAt G (rename σ e) u ↔ OddAt G e u :=
    fun e u => ((renames inj sur G e).oddAt u).symm
  have trial (R : Nat → Bool) (t : Nat) :
      replace (rename σ c) R (rename σ c t).val (σ h) =
        rename σ (replace c R (c t).val h) :=
    rename_replace inj c R (c t) h
  simp only [exceptional, away, trial, odd]

theorem permissible_iff (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (Z : Zone G) (c : Coloring n) : permissible Z (rename σ c) ↔ permissible Z c := by
  constructor
  · rintro ⟨b, free, ok⟩
    obtain ⟨a, rfl⟩ := sur b
    exact ⟨a, fun u hu e => free u hu (congrArg σ e),
      fun bad => ok ((exceptional_iff inj sur Z c a).mpr bad)⟩
  · rintro ⟨a, free, ok⟩
    exact ⟨σ a, fun u hu e => free u hu (inj e),
      fun bad => ok ((exceptional_iff inj sur Z c a).mp bad)⟩

theorem stable_iff (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (Z : Zone G) (c : Coloring n) : stable Z (rename σ c) ↔ stable Z c := by
  constructor
  · rintro ⟨b, free, lock⟩
    obtain ⟨a, rfl⟩ := sur b
    refine ⟨a, fun u hu e => free u hu (congrArg σ e), ?_⟩
    intro f hf
    obtain ⟨u, hu, m, e⟩ := lock f hf
    exact ⟨u, hu, m, inj e⟩
  · rintro ⟨a, free, lock⟩
    refine ⟨σ a, fun u hu e => free u hu (inj e), ?_⟩
    intro f hf
    obtain ⟨u, hu, m, e⟩ := lock f hf
    exact ⟨u, hu, m, congrArg σ e⟩

theorem ready_iff (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (Z : Zone G) (c : Coloring n) : Ready Z (rename σ c) ↔ Ready Z c := by
  simp only [Ready, goodOn, proper_rename inj, permissible_iff inj sur,
    ← (renames inj sur G c).oddAt]

theorem ordered_iff {I : Type} (inj : Function.Injective σ) (sur : Function.Surjective σ)
    (zones : I → Zone G) (c : Coloring n) (L : List I) :
    Ordered zones (rename σ c) L ↔ Ordered zones c L := by
  cases L <;> simp only [Ordered, permissible_iff inj sur, stable_iff inj sur]

def Avoids (Z : Zone G) (c : Coloring n) (x h : Fin n) : Prop :=
  ∀ u ∈ Z.boundary, c u ≠ x ∧ c u ≠ h

def parent (Z : Zone G) (u : Nat) : Bool :=
  !Z.inside u && decide (u ∉ Z.boundary)

def temporary (Z : Zone G) (c : Coloring n) (x h : Fin n) : Coloring n :=
  swapped c (parent Z) x h

theorem fixed_inside (hu : Z.inside v = true) : temporary Z c x h v = c v := by
  simp [temporary, swapped, parent, hu]

theorem fixed_boundary (hu : v ∈ Z.boundary) : temporary Z c x h v = c v := by
  simp [temporary, swapped, parent, hu]

theorem exterior (free : Avoids Z c x h) (hu : Z.inside v = false) :
    temporary Z c x h v = trans x h (c v) := by
  by_cases m : v ∈ Z.boundary
  · obtain ⟨a, b⟩ := free v m
    rw [fixed_boundary m]
    simp [KTreeGraph.LocalRepair.trans, a, b]
  · simp [temporary, swapped, parent, hu, m]

theorem temporary_proper (s : Simple G) (p : Proper G c) (free : Avoids Z c x h) :
    Proper G (temporary Z c x h) := by
  intro u w e
  cases a : Z.inside u <;> cases b : Z.inside w
  · rw [exterior free a, exterior free b]
    exact fun eq => p e (trans_injective x h eq)
  · rw [fixed_boundary (Z.separate b a (s.symm e)), fixed_inside b]
    exact p e
  · rw [fixed_inside a, fixed_boundary (Z.separate a b e)]
    exact p e
  · rw [fixed_inside a, fixed_inside b]
    exact p e

/-- An off-face parent vertex and all its open neighbours see exactly
the same permutation, even after an additional repair confined inside. -/
theorem parent_star (s : Simple G) (free : Avoids Z c x h)
    (agree : ∀ u, Z.inside u = false → d u = temporary Z c x h u)
    (pv : parent Z v = true) :
    d v = trans x h (c v) ∧ ∀ u, G.Adj v u → d u = trans x h (c u) := by
  simp only [parent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at pv
  refine ⟨(agree v pv.1).trans (exterior free pv.1), ?_⟩
  intro u e
  have out : Z.inside u = false := by
    cases h' : Z.inside u
    · rfl
    · exact (pv.2 (Z.separate h' pv.1 (s.symm e))).elim
  exact (agree u out).trans (exterior free out)

theorem parent_count (s : Simple G) (free : Avoids Z c x h)
    (agree : ∀ u, Z.inside u = false → d u = temporary Z c x h u)
    (pv : parent Z v = true) (i : Fin n) :
    multiplicity G d v (trans x h i) = multiplicity G c v i := by
  apply List.countP_congr
  intro u _
  simp only [Bool.and_eq_true, beq_iff_eq]
  apply and_congr_right
  intro e
  rw [(parent_star s free agree pv).2 u e]
  exact ⟨fun eq => trans_injective x h eq, congrArg (trans x h)⟩

theorem parent_odd (s : Simple G) (free : Avoids Z c x h)
    (agree : ∀ u, Z.inside u = false → d u = temporary Z c x h u)
    (pv : parent Z v = true) : OddAt G d v ↔ OddAt G c v := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨trans x h i, ?_⟩
    rw [← parent_count s free agree pv, trans_twice]
    exact hi
  · rintro ⟨i, hi⟩
    exact ⟨trans x h i, by rwa [parent_count s free agree pv]⟩

theorem restore_fixed (free : Avoids Z c x h)
    (agree : ∀ u, Z.inside u = false → d u = temporary Z c x h u)
    (out : Z.inside v = false) : rename (trans x h) d v = c v := by
  unfold rename
  rw [agree v out, exterior free out, trans_twice]

theorem trans_surjective (x h : Fin n) : Function.Surjective (trans x h) :=
  fun i => ⟨trans x h i, trans_twice x h i⟩

/-- The second permutation restores every exterior colour while retaining
the outcome of a successful branch call. -/
theorem restore_result (free : Avoids Z c x h) (sol : Result Z (temporary Z c x h) d) :
    Result Z c (rename (trans x h) d) := by
  have a := renames (trans_injective x h) (trans_surjective x h) G d
  exact ⟨(proper_rename (trans_injective x h)).mpr sol.proper,
    fun _ out => restore_fixed free sol.fixed out,
    fun u hu => (a.oddAt u).mp (sol.boundary u hu),
    fun u hu => (a.oddAt u).mp (sol.interior u hu)⟩


/-! Computing the effect on the boundary, where the preceding neighbourhood
argument does not apply. -/

open Blockers

private theorem indicator (a x h : Fin n) (b e : Bool) (i : Nat) :
    (e && decide ((if b then trans x h a else a).val = i)) =
      ((e && decide (a.val = i)) ^^
        (((b && e && decide (a.val = x.val)) ^^ (b && e && decide (a.val = h.val)))
        && pair h.val x.val i)) := by
  by_cases ax : a = x
  · subst a
    by_cases xh : x = h
    · subst x
      cases b <;> cases e <;> simp [KTreeGraph.LocalRepair.trans, pair]
    have vx : x.val ≠ h.val := fun eq => xh (Fin.ext eq)
    cases b <;> cases e <;>
      simp [KTreeGraph.LocalRepair.trans, pair, vx, eq_comm (a := i)]
    cases decide (x.val = i) <;> cases decide (h.val = i) <;> decide
  by_cases ah : a = h
  · subst a
    have vx : h.val ≠ x.val := fun eq => ax (Fin.ext eq)
    cases b <;> cases e <;>
      simp [KTreeGraph.LocalRepair.trans, pair, ax, vx, eq_comm (a := i)]
  have vx : a.val ≠ x.val := fun eq => ax (Fin.ext eq)
  have vh : a.val ≠ h.val := fun eq => ah (Fin.ext eq)
  simp [KTreeGraph.LocalRepair.trans, ax, ah, vx, vh]

/-- In particular this computes the change even for a vertex of the separator.
The two parities are the actual contributions of its parent-side neighbours. -/
theorem temporary_row (Z : Zone G) (c : Coloring n) (x h : Fin n) (v : Nat) :
    row G (temporary Z c x h) v =
      change (row G c v) h.val x.val
        (region G c (parent Z) v x.val ^^ region G c (parent Z) v h.val) := by
  funext i
  unfold row temporary swapped
  rw [funext (fun u => indicator (c u) x h (parent Z u) (G.edge v u) i)]
  rw [parity_xor]
  cases bit : pair h.val x.val i
  · have empty : parity G.verts (fun _ => false) = false :=
      parity_of_false fun _ _ => by decide
    cases d : region G c (parent Z) v x.val ^^ region G c (parent Z) v h.val <;>
      simp [change, bit, empty]
  · simp only [Bool.and_true, parity_xor]
    cases d : region G c (parent Z) v x.val ^^ region G c (parent Z) v h.val <;>
      unfold region at d <;> rw [d] <;> simp [change, bit]

theorem flip (Z : Zone G) (c : Coloring n) (ne : x ≠ h)
    (diff : region G c (parent Z) v x.val ≠ region G c (parent Z) v h.val) :
    row G (temporary Z c x h) v h.val = !(row G c v h.val) := by
  have on : (region G c (parent Z) v x.val ^^ region G c (parent Z) v h.val) = true := by
    cases l : region G c (parent Z) v x.val <;>
      cases r : region G c (parent Z) v h.val <;> simp_all
  rw [temporary_row, on]
  have vx : h.val ≠ x.val := fun eq => ne.symm (Fin.ext eq)
  simp [change, pair, vx]

/-- The reverse-path case of §4. The only structural information used here
is that exactly one parent-side neighbour remains and has one of the two colours. -/
theorem single_flip (s : Simple G) (Z : Zone G) (c : Coloring n) (ne : x ≠ h)
    {u : Nat} (edge : G.Adj v u) (on : parent Z u = true)
    (one : ∀ y, G.Adj v y → parent Z y = true → y = u) (choice : c u = x ∨ c u = h) :
    row G (temporary Z c x h) v h.val = !(row G c v h.val) := by
  have counts (i : Fin n) : region G c (parent Z) v i.val = decide (c u = i) := by
    have eq : (G.verts.countP fun y =>
        parent Z y && G.edge v y && decide ((c y).val = i.val)) =
        if c u = i then G.verts.count u else 0 := by
      split
      · rename_i e
        rw [List.count_eq_countP]
        apply List.countP_congr
        intro y _
        simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj, beq_iff_eq]
        exact ⟨fun p => one y p.1.2 p.1.1, fun f => f.symm ▸ And.intro ⟨on,edge⟩ e⟩
      · rename_i e
        apply List.countP_eq_zero.mpr
        intro y _ p
        simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj] at p
        exact e ((one y p.1.2 p.1.1) ▸ p.2)
    unfold region parity
    rw [eq, s.nodup.count, if_pos (s.ends edge).2.1]
    split <;> simp_all
  apply flip Z c ne
  rw [counts, counts]
  rcases choice with a | a <;> simp [a, ne, ne.symm]

/-! Actual unions of components of the graph with the separator removed.
Seeds may select several parent-side components at a face junction. -/

inductive Reached (G : Graph) (F : List Nat) (seed : Nat → Prop) : Nat → Prop where
  | start {v : Nat} (mem : v ∈ G.verts) (src : seed v) (off : v ∉ F) : Reached G F seed v
  | next {u v : Nat} (prev : Reached G F seed u) (edge : G.Adj u v) (off : v ∉ F) :
      Reached G F seed v

theorem Reached.off {F : List Nat} {seed : Nat → Prop} (r : Reached G F seed v) :
    v ∉ F := by
  cases r with
  | start _ _ h => exact h
  | next _ _ h => exact h

/-- The interior is the rest of the graph off F. No exceptional-bag metadata
is necessary for the cut itself. -/
noncomputable def cut (s : Simple G) (F : List Nat) (seed : Nat → Prop) : Zone G := by
  classical
  refine ⟨F, fun u => decide (u ∈ G.verts ∧ u ∉ F ∧ ¬Reached G F seed u), ?_, ?_, none⟩
  · intro u v au av adj
    simp only [decide_eq_true_eq] at au
    apply Classical.byContradiction
    intro off
    have notReach : ¬Reached G F seed v := fun r => au.2.2 (.next r (s.symm adj) au.2.1)
    have outside : v ∈ G.verts ∧ v ∉ F ∧ ¬Reached G F seed v :=
      ⟨(s.ends adj).2.1, off, notReach⟩
    simp [outside] at av
  · intro u hu
    simp [hu]

theorem cut_parent (s : Simple G) (F : List Nat) (seed : Nat → Prop) (mem : v ∈ G.verts) :
    parent (cut s F seed) v = true ↔ Reached G F seed v := by
  classical
  simp only [parent, cut, mem, true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact ⟨fun e => Classical.byContradiction fun h => e.1 ⟨of_decide_eq_true e.2,h⟩,
    fun r => ⟨fun e => e.2 r,decide_eq_true r.off⟩⟩

end KTreeGraph.SeparatorSwap
namespace KTreeGraph.SeparatorSwap

open KTreeGraph.Composition KTreeGraph.LocalRepair

/-- A parent-side change may be undone on the trial *before* recursing.
The descendants are the same regions, in the same order, with relabelled
witnesses. The outside of the original region then has its input colours. -/
def restore_step {G : Graph} {I : Type} {n : Nat} {c : Coloring n}
    {x h : Fin n} {Z : I → Zone G} {i : I} {rank : I → Nat}
    (free : Avoids (Z i) c x h)
    (w : Step Z rank i (temporary (Z i) c x h)) : Step Z rank i c where
  trial := rename (trans x h) w.trial
  M := w.M
  L := w.L
  proper := (proper_rename (trans_injective x h)).mpr w.proper
  fixed := fun _ out => restore_fixed free w.fixed out
  common := w.common
  apart := w.apart
  interior := w.interior
  smaller := w.smaller
  front := fun u hu =>
    ((renames (trans_injective x h) (trans_surjective x h) G w.trial).oddAt u).mp
      (w.front u hu)
  complete := fun u m miss =>
    ((renames (trans_injective x h) (trans_surjective x h) G w.trial).oddAt u).mp
      (w.complete u m miss)
  order := (ordered_iff (trans_injective x h) (trans_surjective x h) Z w.trial w.L).mpr w.order

end KTreeGraph.SeparatorSwap
