import Std

/-!
R286 §§2, 6. Seats have distinct colours and are identified by those colours.
Rows are extended by zero outside the palette. D v x is the parity of neighbours
of colour x in the region being changed. The statements below are algebraic:
they concern the rows supplied by the graph argument, not a model of a k-tree.
-/

namespace Blockers

abbrev Row := Nat → Bool
abbrev Table := Nat → Row
def zero : Row := fun _ => false
def pair (h x : Nat) : Row := fun i => decide (i = h) ^^ decide (i = x)
def change (r : Row) (h x : Nat) (d : Bool) : Row :=
  if d then fun i => r i ^^ pair h x i else r

theorem witnessed {r : Row} {x : Nat} (hx : r x = true) : r ≠ zero := by
  intro he
  rw [he] at hx
  contradiction

theorem untouched (r : Row) (d : Bool) {h x i : Nat} (hi : i ≠ h) (ix : i ≠ x) :
    change r h x d i = r i := by
  cases d <;> simp [change, pair, hi, ix]

theorem blocked_iff {r : Row} {h x : Nat} {d : Bool} (hr : r ≠ zero) :
    change r h x d = zero ↔ d = true ∧ r = pair h x := by
  cases d
  · simp [change, hr]
  constructor
  · intro e
    refine ⟨rfl, funext fun i => ?_⟩
    have g := congrFun e i
    simp [change, zero] at g
    exact g
  · rintro ⟨_, rfl⟩
    funext i
    simp [change, zero]

theorem pair_cancel {h x y : Nat} (eq : pair h x = pair h y) : x = y := by
  apply Classical.byContradiction
  intro hn
  have g := congrFun eq x
  by_cases hh : x = h <;> simp [pair, hh, hn] at g
  exact hn (hh.trans g)

theorem pair_first {h x : Nat} (ne : h ≠ x) : pair h x h = true := by
  simp [pair, ne]

theorem pair_last {h x : Nat} (ne : x ≠ h) : pair h x x = true := by
  simp [pair, ne]

theorem pair_other {h x i : Nat} (ih : i ≠ h) (ix : i ≠ x) : pair h x i = false := by
  simp [pair, ih, ix]

theorem pair_mem {h x i : Nat} (e : pair h x i = true) : i = h ∨ i = x := by
  by_cases ih : i = h
  · exact .inl ih
  by_cases ix : i = x
  · exact .inr ix
  rw [pair_other ih ix] at e
  contradiction

/-- A finite bijection, with both directions defined on the ambient colours.
Only their restrictions to V and X are specified. -/
structure Matching (V X : List Nat) (π f : Nat → Nat) : Prop where
  image : ∀ v ∈ V, π v ∈ X
  preimage : ∀ x ∈ X, f x ∈ V
  left : ∀ v ∈ V, f (π v) = v
  right : ∀ x ∈ X, π (f x) = x

theorem Matching.injective {V X : List Nat} {π f : Nat → Nat}
    (m : Matching V X π f) {v w : Nat} (hv : v ∈ V) (hw : w ∈ V)
    (e : π v = π w) : v = w :=
  (m.left v hv).symm.trans ((congrArg f e).trans (m.left w hw))

/-- Equal counts force coverage of every seat. This also applies to the
unequal sets V = M minus q and X = M minus a in the one-choice case. -/
theorem matched {V X : List Nat} (nd : X.Nodup) (size : X.length = V.length)
    {R : Nat → Nat → Prop}
    (one : ∀ v ∈ V, ∀ x ∈ X, ∀ y ∈ X, R v x → R v y → x = y)
    (cover : ∀ x ∈ X, ∃ v ∈ V, R v x) :
    ∃ π f, Matching V X π f ∧ ∀ v ∈ V, R v (π v) := by
  classical
  have ex (x : Nat) : ∃ v, x ∈ X → v ∈ V ∧ R v x := by
    by_cases hx : x ∈ X
    · obtain ⟨v, hv, h⟩ := cover x hx
      exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  let f := fun x => Classical.choose (ex x)
  have spec (x : Nat) (hx : x ∈ X) : f x ∈ V ∧ R (f x) x :=
    Classical.choose_spec (ex x) hx
  have noDupMap : (X.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy hxy e
    have gy := (spec y hy).2
    rw [← e] at gy
    exact hxy (one _ (spec x hx).1 x hx y hy (spec x hx).2 gy)
  have all (v : Nat) (hv : v ∈ V) : v ∈ X.map f := by
    apply Classical.byContradiction
    intro hn
    have nm : (v :: X.map f).Nodup := List.nodup_cons.mpr ⟨hn, noDupMap⟩
    have sub : v :: X.map f ⊆ V := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (spec x hx).1
    have le := nm.length_le_of_subset sub
    simp [size] at le
    omega
  have inv (v : Nat) : ∃ x, v ∈ V → x ∈ X ∧ f x = v := by
    by_cases hv : v ∈ V
    · obtain ⟨x, g⟩ := List.mem_map.mp (all v hv)
      exact ⟨x, fun _ => g⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  let π := fun v => Classical.choose (inv v)
  have ps (v : Nat) (hv : v ∈ V) : π v ∈ X ∧ f (π v) = v :=
    Classical.choose_spec (inv v) hv
  have rel (v : Nat) (hv : v ∈ V) : R v (π v) := by
    have g := (spec _ (ps v hv).1).2
    rw [(ps v hv).2] at g
    exact g
  refine ⟨π, f, ⟨fun v hv => (ps v hv).1, fun x hx => (spec x hx).1,
    fun v hv => (ps v hv).2, ?_⟩, rel⟩
  intro x hx
  have hv := (spec x hx).1
  exact one _ hv _ (ps _ hv).1 x hx (rel _ hv) (spec x hx).2

def Blocked (V X : List Nat) (H D : Table) (h : Nat) : Prop :=
  ∀ x ∈ X, ∃ v ∈ V, change (H v) h x (D v x) = zero

theorem blocker_matching {V X : List Nat} {H D : Table} {h : Nat}
    (nd : X.Nodup) (size : X.length = V.length)
    (nz : ∀ v ∈ V, H v ≠ zero) (blocked : Blocked V X H D h) :
    ∃ π f, Matching V X π f ∧ ∀ v ∈ V, D v (π v) = true ∧ H v = pair h (π v) := by
  apply matched nd size (R := fun v x => D v x = true ∧ H v = pair h x)
  · intro v _ x _ y _ gx gy
    exact pair_cancel (gx.2.symm.trans gy.2)
  intro x hx
  obtain ⟨v, hv, g⟩ := blocked x hx
  exact ⟨v, hv, (blocked_iff (nz v hv)).mp g⟩

/-- Equation (1) including the odd count and the inverse permutation. -/
theorem blocker_permutation {T : List Nat} {H D : Table} {h : Nat}
    (nd : T.Nodup) (outside : h ∉ T)
    (nz : ∀ v ∈ T, H v ≠ zero) (proper : ∀ v ∈ T, H v v = false)
    (blocked : Blocked T T H D h) :
    ∃ π f, Matching T T π f ∧ ∀ v ∈ T,
      π v ≠ v ∧ H v = pair h (π v) ∧ D v (π v) = true := by
  obtain ⟨π, f, m, g⟩ := blocker_matching nd rfl nz blocked
  refine ⟨π, f, m, fun v hv => ⟨?_, (g v hv).2, (g v hv).1⟩⟩
  intro e
  have ne : v ≠ h := fun he => outside (he ▸ hv)
  have bad := proper v hv
  rw [(g v hv).2, e, pair_last ne] at bad
  contradiction

/-- Section 6. H is the old whole-graph row, D counts strict descendants.
The diagonal conditions come from properness. -/
structure Bag where
  M : List Nat
  q : Nat
  h : Nat
  H : Table
  D : Table
  nd : M.Nodup
  inside : q ∈ M
  outside : h ∉ M
  nz : ∀ v ∈ M, H v ≠ zero
  proper : ∀ v ∈ M, H v v = false
  diagonal : ∀ v ∈ M, D v v = false
  clean : H q h = false

namespace Bag

variable (B : Bag)

def after (a v : Nat) : Row := change (B.H v) B.h a (B.D v a)
def Good (a : Nat) : Prop := a ∈ B.M ∧ ∀ v ∈ B.M, B.after a v ≠ zero

theorem ne_h {x : Nat} (hx : x ∈ B.M) : x ≠ B.h := fun e => B.outside (e ▸ hx)

theorem after_proper {a v : Nat} (hv : v ∈ B.M) : B.after a v v = false := by
  by_cases e : v = a
  · subst a
    simp [after, B.diagonal v hv, change, B.proper v hv]
  exact (untouched _ _ (B.ne_h hv) e).trans (B.proper v hv)

theorem q_safe {a : Nat} (ha : a ∈ B.M) : B.after a B.q ≠ zero := by
  intro e
  have g := ((blocked_iff (B.nz _ B.inside)).mp e).2
  have bad := B.clean
  rw [g, pair_first (B.ne_h ha).symm] at bad
  contradiction

theorem failed {a : Nat} (ha : a ∈ B.M) (ng : ¬ B.Good a) :
    ∃ v ∈ B.M, B.after a v = zero := by
  apply Classical.byContradiction
  intro no
  exact ng ⟨ha, fun v hv e => no ⟨v, hv, e⟩⟩

theorem good_exists : ∃ a, B.Good a := by
  apply Classical.byContradiction
  intro none
  have bl : Blocked B.M B.M B.H B.D B.h :=
    fun x hx => B.failed hx (fun g => none ⟨x, g⟩)
  obtain ⟨π, _, m, g⟩ := blocker_matching B.nd rfl B.nz bl
  exact B.q_safe (m.image _ B.inside) ((blocked_iff (B.nz _ B.inside)).mpr (g _ B.inside))

/-- Necessary exception data. A counts the neighbours in the strict
descendants of the new bag of the branch omitting a, after changing a.
The incoming direction (a = q) cannot be such a branch. -/
def Obstructed (a : Nat) (A : Table) : Prop :=
  a ≠ B.q ∧ Blocked (B.M.erase a) (B.M.erase a) (B.after a) A a

structure Pattern (a : Nat) (A : Table) (π f : Nat → Nat) : Prop where
  good : B.Good a
  aq : a ≠ B.q
  m : Matching (B.M.erase a) (B.M.erase a) π f
  derange : ∀ v ∈ B.M.erase a, π v ≠ v
  count : ∀ v ∈ B.M.erase a, A v (π v) = true
  eq : ∀ v ∈ B.M.erase a, B.after a v = pair a (π v)
  old : ∀ v ∈ B.M.erase a, B.H v = pair a (π v) ∨ B.H v = pair B.h (π v)
  qrow : B.H B.q = pair a (π B.q)
  qpar : B.D B.q a = false

theorem before_pair {r : Row} {h a z : Nat} {d : Bool}
    (e : change r h a d = pair a z) :
    r = if d then pair h z else pair a z := by
  cases d
  · exact e
  funext i
  have g := congrFun e i
  simp only [change, pair, if_true] at g ⊢
  cases hi : decide (i = h) <;> cases ai : decide (i = a) <;>
    cases zi : decide (i = z) <;> cases ri : r i <;>
    simp only [hi, ai, zi, ri] at g <;> first | rfl | contradiction

/-- Equation (3), with no permutation among the input hypotheses. -/
theorem pattern_of_obstructed {a : Nat} {A : Table}
    (ga : B.Good a) (oa : B.Obstructed a A) : ∃ π f, B.Pattern a A π f := by
  have mem (v : Nat) (hv : v ∈ B.M.erase a) := (B.nd.mem_erase_iff.mp hv).2
  have outside : a ∉ B.M.erase a := fun ha => (B.nd.mem_erase_iff.mp ha).1 rfl
  obtain ⟨π, f, m, t⟩ := blocker_permutation (B.nd.erase a) outside
    (fun v hv => ga.2 v (mem v hv)) (fun v hv => B.after_proper (mem v hv)) oa.2
  have old (v : Nat) (hv : v ∈ B.M.erase a) := before_pair (t v hv).2.1
  have hq : B.q ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨oa.1.symm, B.inside⟩
  have eq := old B.q hq
  have dp : B.D B.q a = false := by
    cases d : B.D B.q a
    · rfl
    rw [d, if_pos rfl] at eq
    have bad := B.clean
    rw [eq, pair_first (B.ne_h (mem _ (m.image _ hq))).symm] at bad
    contradiction
  rw [dp] at eq
  refine ⟨π, f, ga, oa.1, m, fun v hv => (t v hv).1,
    fun v hv => (t v hv).2.2, fun v hv => (t v hv).2.1, ?_, eq, dp⟩
  intro v hv
  rw [old v hv]
  cases B.D v a
  · exact .inl rfl
  · exact .inr rfl

variable {B}

theorem Pattern.qmem {a : Nat} {A : Table} {π f : Nat → Nat}
    (p : B.Pattern a A π f) : B.q ∈ B.M.erase a :=
  B.nd.mem_erase_iff.mpr ⟨p.aq.symm, B.inside⟩

theorem Pattern.qbit {a : Nat} {A : Table} {π f : Nat → Nat}
    (p : B.Pattern a A π f) : B.H B.q a = true := by
  rw [p.qrow, pair_first (B.nd.mem_erase_iff.mp (p.m.image _ p.qmem)).1.symm]

/-- If every good choice has an exception, G is contained in two colours. -/
theorem at_most_two (B : Bag) (all : ∀ a, B.Good a → ∃ A, B.Obstructed a A) :
    ∃ a z, B.Good a ∧ a ≠ z ∧ ∀ b, B.Good b → b = a ∨ b = z := by
  obtain ⟨a, ga⟩ := B.good_exists
  obtain ⟨A, oa⟩ := all a ga
  obtain ⟨π, f, p⟩ := B.pattern_of_obstructed ga oa
  refine ⟨a, π B.q, ga, (B.nd.mem_erase_iff.mp (p.m.image _ p.qmem)).1.symm, ?_⟩
  intro b gb
  obtain ⟨C, ob⟩ := all b gb
  obtain ⟨_, _, t⟩ := B.pattern_of_obstructed gb ob
  have g := t.qbit
  rw [p.qrow] at g
  exact pair_mem g


variable {a b : Nat} {A C : Table} {π f ρ g : Nat → Nat}

theorem Pattern.image_data (p : B.Pattern a A π f) {v : Nat} (hv : v ∈ B.M.erase a) :
    π v ≠ a ∧ π v ∈ B.M := B.nd.mem_erase_iff.mp (p.m.image _ hv)

theorem Pattern.old_bit (p : B.Pattern a A π f) {v : Nat} (hv : v ∈ B.M.erase a) :
    B.H v (π v) = true := by
  obtain ⟨ne, mem⟩ := p.image_data hv
  rcases p.old v hv with e | e
  · rw [e, pair_last ne]
  · rw [e, pair_last (B.ne_h mem)]

/-- In the one-choice case every seat other than q must block one colour.
The row at a is forced by the missing preimage of π(q). -/
theorem single_rows (p : B.Pattern a A π f) (only : ∀ x, B.Good x → x = a) :
    B.H a = pair B.h (π B.q) ∧
    ∀ v ∈ B.M.erase a, v ≠ B.q → B.H v = pair B.h (π v) := by
  have bad : Blocked (B.M.erase B.q) (B.M.erase a) B.H B.D B.h := by
    intro x hx
    obtain ⟨n, m⟩ := B.nd.mem_erase_iff.mp hx
    obtain ⟨v, hv, e⟩ := B.failed m (fun t => n (only x t))
    have nq : v ≠ B.q := by
      intro eq
      subst v
      exact B.q_safe m e
    exact ⟨v, B.nd.mem_erase_iff.mpr ⟨nq, hv⟩, e⟩
  have size : (B.M.erase a).length = (B.M.erase B.q).length := by
    rw [List.length_erase_of_mem p.good.1, List.length_erase_of_mem B.inside]
  obtain ⟨t, u, m, r⟩ := blocker_matching (B.nd.erase a) size
    (fun v hv => B.nz v (B.nd.mem_erase_iff.mp hv).2) bad
  have same (v : Nat) (hv : v ∈ B.M.erase a) (nq : v ≠ B.q) : t v = π v := by
    have vv : v ∈ B.M.erase B.q :=
      B.nd.mem_erase_iff.mpr ⟨nq, (B.nd.mem_erase_iff.mp hv).2⟩
    have e := p.old_bit hv
    rw [(r v vv).2] at e
    exact ((pair_mem e).resolve_left (B.ne_h (p.image_data hv).2)).symm
  constructor
  · have z := p.m.image _ p.qmem
    have vv := m.preimage _ z
    have eq := m.right _ z
    have ha : u (π B.q) = a := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨nq, vm⟩ := B.nd.mem_erase_iff.mp vv
      have hv : u (π B.q) ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨ne, vm⟩
      exact nq (p.m.injective hv p.qmem ((same _ hv nq).symm.trans eq))
    have row := (r _ vv).2
    rw [eq, ha] at row
    exact row
  intro v hv nq
  have vv : v ∈ B.M.erase B.q :=
    B.nd.mem_erase_iff.mpr ⟨nq, (B.nd.mem_erase_iff.mp hv).2⟩
  rw [(r _ vv).2, same v hv nq]

/-- Change a outside branch b, and x inside it. Y records the original
parities inside b. XOR removes the b contribution from the total D. -/
def singleChange (B : Bag) (a x : Nat) (Y : Table) (v : Nat) : Row :=
  change (change (B.H v) B.h a (B.D v a ^^ Y v a)) B.h x (Y v x)

theorem single_repair (p : B.Pattern a A π f) (only : ∀ x, B.Good x → x = a)
    (hb : b ∈ B.M.erase a) (bq : b ≠ B.q)
    {Y : Table} (omitted : ∀ i, Y b i = false) (odd : Y B.q a = true) :
    let x := π b
    x ≠ a ∧ x ≠ b ∧ x ≠ π B.q ∧
    (∀ v ∈ B.M, B.singleChange a x Y v ≠ zero) ∧
    B.singleChange a x Y B.q a = false ∧
    ∀ t, t ≠ a → B.singleChange a x Y B.q ≠ pair a t := by
  have xa := (p.image_data hb).1
  have xz : π b ≠ π B.q := fun e => bq (p.m.injective hb p.qmem e)
  have za := (p.image_data p.qmem).1
  have zh := B.ne_h (p.image_data p.qmem).2
  have qa : B.singleChange a (π b) Y B.q a = false := by
    unfold singleChange
    rw [untouched _ _ (B.ne_h p.good.1) xa.symm, p.qpar, odd]
    simp [change, pair, B.ne_h p.good.1, p.qbit]
  refine ⟨xa, p.derange _ hb, xz, ?_, qa, ?_⟩
  · intro v hv
    by_cases va : v = a
    · subst v
      apply witnessed (x := π B.q)
      unfold singleChange
      rw [untouched _ _ zh xz.symm, untouched _ _ zh za, (single_rows p only).1, pair_last zh]
    have vm : v ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨va, hv⟩
    obtain ⟨na, mem⟩ := p.image_data vm
    apply witnessed (x := π v)
    unfold singleChange
    by_cases vb : v = b
    · subst v
      rw [omitted (π b)]
      change change (B.H b) B.h a _ (π b) = true
      rw [untouched _ _ (B.ne_h mem) na, p.old_bit vm]
    have nx : π v ≠ π b := fun e => vb (p.m.injective vm hb e)
    rw [untouched _ _ (B.ne_h mem) nx, untouched _ _ (B.ne_h mem) na, p.old_bit vm]
  intro t ta e
  rw [e, pair_first ta.symm] at qa
  contradiction

/-- A branch contributing odd parity must exist among the other branches.
The decomposition hypothesis separates the single occurrence in branch a. -/
theorem other_odd_branch (p : B.Pattern a A π f) (others : List Nat) (Y : Nat → Table)
    (total : B.D B.q a =
      (true ^^ others.foldr (fun b d => Y b B.q a ^^ d) false)) :
    ∃ b ∈ others, Y b B.q a = true := by
  apply Classical.byContradiction
  intro no
  have even (xs : List Nat) (sub : xs ⊆ others) :
      xs.foldr (fun b d => Y b B.q a ^^ d) false = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e : Y x B.q a = false := by
        cases hx : Y x B.q a
        · rfl
        exact (no ⟨x, sub (List.mem_cons_self ..), hx⟩).elim
      rw [List.foldr_cons, e, ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      rfl
  rw [p.qpar, even others (fun _ h => h)] at total
  contradiction


theorem double_q (p : B.Pattern a A π f) (t : B.Pattern b C ρ g) (ab : a ≠ b) :
    π B.q = b := by
  have e := t.qbit
  rw [p.qrow] at e
  exact ((pair_mem e).resolve_left ab.symm).symm

theorem double_avoid (p : B.Pattern a A π f) (t : B.Pattern b C ρ g) (ab : a ≠ b)
    {v : Nat} (hv : v ∈ B.M.erase a) (vq : v ≠ B.q) : π v ≠ b := by
  intro e
  exact vq (p.m.injective hv p.qmem (e.trans (double_q p t ab).symm))

/-- The common protected bit at each ordinary seat in the two-choice case. -/
theorem double_rows (p : B.Pattern a A π f) (t : B.Pattern b C ρ g) (ab : a ≠ b)
    {v : Nat} (va : v ∈ B.M.erase a) (vb : v ∈ B.M.erase b) (vq : v ≠ B.q) :
    π v = ρ v ∧ B.H v = pair B.h (π v) := by
  have zb := double_avoid p t ab va vq
  have za := (p.image_data va).1
  have zh := B.ne_h (p.image_data va).2
  have e := p.old_bit va
  have same : π v = ρ v := by
    rcases t.old v vb with r | r
    · rw [r] at e
      exact (pair_mem e).resolve_left zb
    rw [r] at e
    exact (pair_mem e).resolve_left zh
  refine ⟨same, (p.old v va).resolve_left ?_⟩
  intro wrong
  have has : B.H v a = true := by rw [wrong, pair_first za.symm]
  rcases t.old v vb with r | r
  · rw [r, ← same, pair_other ab za.symm] at has
    contradiction
  rw [r, ← same, pair_other (B.ne_h p.good.1) za.symm] at has
  contradiction

/-- For k ≥ 3 the bag has at least four seats. -/
theorem fourth (B : Bag) (size : 4 ≤ B.M.length) (a b : Nat) :
    ∃ v ∈ B.M, v ≠ a ∧ v ≠ b ∧ v ≠ B.q := by
  apply Classical.byContradiction
  intro no
  have sub : B.M ⊆ [a, b, B.q] := by
    intro v hv
    by_cases va : v = a
    · simp [va]
    by_cases vb : v = b
    · simp [vb]
    by_cases vq : v = B.q
    · simp [vq]
    exact (no ⟨v, hv, va, vb, vq⟩).elim
  have le := B.nd.length_le_of_subset sub
  change B.M.length ≤ 3 at le
  omega

/-- Y,W are the original counts on the two branches and R the remaining
counts. The two z toggles have combined parity Y(v,z) XOR W(v,z). -/
def doubleChange (B : Bag) (a z : Nat) (Y W R : Table) (v : Nat) : Row :=
  change (change (B.H v) B.h a (R v a)) B.h z (Y v z ^^ W v z)

theorem keep_double {Y W R : Table} {v i z : Nat}
    (hi : B.H v i = true) (ih : i ≠ B.h) (ia : i ≠ a) (iz : i ≠ z) :
    B.doubleChange a z Y W R v ≠ zero := by
  apply witnessed (x := i)
  unfold doubleChange
  rw [untouched _ _ ih iz, untouched _ _ ih ia, hi]

/-- A branch's first new seat has colour a before and h after replacement.
Outside {a,h}, the original counts on the entire branch equal the counts
used for (1) below that first seat. -/
def SameCounts (B : Bag) (a : Nat) (A Y : Table) : Prop :=
  ∀ v ∈ B.M.erase a, ∀ i, i ≠ a → i ≠ B.h → Y v i = A v i

theorem double_repair (p : B.Pattern a A π f) (t : B.Pattern b C ρ g)
    (ab : a ≠ b) (size : 4 ≤ B.M.length)
    {Y W : Table} (ca : B.SameCounts a A Y) (cb : B.SameCounts b C W) (R : Table) :
    ∃ v ∈ B.M, v ≠ a ∧ v ≠ b ∧ v ≠ B.q ∧
      π v = ρ v ∧ π v ≠ a ∧ π v ≠ b ∧
      Y v (π v) = true ∧ W v (π v) = true ∧
      ∀ w ∈ B.M, B.doubleChange a (π v) Y W R w ≠ zero := by
  obtain ⟨v, hv, va, vb, vq⟩ := B.fourth size a b
  have ma : v ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨va, hv⟩
  have mb : v ∈ B.M.erase b := B.nd.mem_erase_iff.mpr ⟨vb, hv⟩
  have same := (double_rows p t ab ma mb vq).1
  have za := (p.image_data ma).1
  have zb := double_avoid p t ab ma vq
  have zh := B.ne_h (p.image_data ma).2
  have y : Y v (π v) = true := (ca v ma _ za zh).trans (p.count v ma)
  have w : W v (π v) = true := by rw [cb v mb _ zb zh, same, t.count v mb]
  refine ⟨v, hv, va, vb, vq, same, za, zb, y, w, ?_⟩
  intro u hu
  by_cases uv : u = v
  · subst u
    apply witnessed (x := π v)
    unfold doubleChange
    rw [y, w]
    change change (B.H v) B.h a _ (π v) = true
    rw [untouched _ _ zh za, p.old_bit ma]
  by_cases uq : u = B.q
  · subst u
    exact keep_double t.qbit (B.ne_h t.good.1) ab.symm zb.symm
  by_cases ua : u = a
  · subst u
    have am : a ∈ B.M.erase b := B.nd.mem_erase_iff.mpr ⟨ab, hu⟩
    have na := double_avoid t p ab.symm am uq
    have ne : ρ a ≠ π v := fun e => uv (t.m.injective am mb (e.trans same))
    exact keep_double (t.old_bit am) (B.ne_h (t.image_data am).2) na ne
  have um : u ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨ua, hu⟩
  have ne : π u ≠ π v := fun e => uv (p.m.injective um ma e)
  exact keep_double (p.old_bit um) (B.ne_h (p.image_data um).2) (p.image_data um).1 ne


/-! Combining the cases. For each branch indexed by the omitted seat a,
tail a v lists, with multiplicity, the original colours seen by v below
that branch's first new vertex. In the exceptional branches the first
vertex has colour a and is adjacent to every seat other than a.
We model the full replacement below that vertex by mapping over the list. -/

def parity (xs : List Nat) (i : Nat) : Bool :=
  xs.foldr (fun x d => decide (x = i) ^^ d) false

def original (tail : Nat → Nat → List Nat) (a : Nat) : Table := fun v i =>
  if v = a then false else parity (a :: tail a v) i

def below (B : Bag) (tail : Nat → Nat → List Nat) (a : Nat) : Table := fun v i =>
  parity ((tail a v).map (fun x => if x = a then B.h else x)) i

theorem parity_unchanged (xs : List Nat) {i a h : Nat} (ia : i ≠ a) (ih : i ≠ h) :
    parity (xs.map (fun x => if x = a then h else x)) i = parity xs i := by
  induction xs with
  | nil => rfl
  | cons x xs ihx =>
    simp only [List.map_cons, parity, List.foldr_cons] at *
    by_cases xa : x = a
    · subst x
      simp [ia.symm, ih.symm, ihx]
    simp [xa, ihx]

theorem same_counts (B : Bag) (tail : Nat → Nat → List Nat) (a : Nat) :
    B.SameCounts a (B.below tail a) (original tail a) := by
  intro v hv i ia ih
  have ne := (B.nd.mem_erase_iff.mp hv).1
  unfold original below
  rw [parity_unchanged _ ia ih]
  simp [ne, parity, ia.symm]

theorem parity_missing {xs : List Nat} {a : Nat} (absent : a ∉ xs) :
    parity xs a = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [parity, List.foldr_cons] at ih ⊢
    simp [Ne.symm absent.1, ih absent.2]

def totals (L : List Nat) (Y : Nat → Table) : Table := fun v i =>
  L.foldr (fun b d => Y b v i ^^ d) false

theorem split_total {L : List Nat} {Y : Nat → Table} {v i : Nat} (m : a ∈ L) :
    totals L Y v i = (Y a v i ^^ totals (L.erase a) Y v i) := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = a
    · subst x
      simp [totals]
    have ma := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    specialize ih ma
    simp only [totals, List.foldr_cons] at ih ⊢
    rw [List.erase_cons_tail (by simpa using e), List.foldr_cons, ih]
    rw [← Bool.xor_assoc, Bool.xor_comm (Y x v i), Bool.xor_assoc]

/-- The hard case of §6, where each good choice leads to an exceptional
outgoing branch. No existence, number, or shape of permutations is assumed.
The two conclusions give the replacement colours and the resulting nonzero
rows. In the single-choice case the row at q also rules out (1) for branch a. -/
theorem section_six (B : Bag) (size : 4 ≤ B.M.length)
    (L : List Nat) (nd : L.Nodup) (labels : ∀ b ∈ L, b ∈ B.M ∧ b ≠ B.q)
    (tail : Nat → Nat → List Nat)
    (sum : B.D = totals L (original tail))
    (all : ∀ a, B.Good a →
      a ∈ L ∧ a ∉ tail a B.q ∧ B.Obstructed a (B.below tail a)) :
    (∃ a b x, B.Good a ∧ (∀ c, B.Good c → c = a) ∧
       a ∈ L ∧ b ∈ L ∧ b ≠ a ∧ x ∈ B.M ∧ x ≠ a ∧ x ≠ b ∧
       (∀ v ∈ B.M, B.singleChange a x (original tail b) v ≠ zero) ∧
       ∀ t, t ≠ a → B.singleChange a x (original tail b) B.q ≠ pair a t) ∨
    (∃ a b z, B.Good a ∧ B.Good b ∧ a ≠ b ∧ a ∈ L ∧ b ∈ L ∧
       z ∈ B.M ∧ z ≠ a ∧ z ≠ b ∧
       ∀ v ∈ B.M, B.doubleChange a z (original tail a) (original tail b)
         (totals ((L.erase a).erase b) (original tail)) v ≠ zero) := by
  obtain ⟨a, ga⟩ := B.good_exists
  obtain ⟨ma, absent, oa⟩ := all a ga
  obtain ⟨π, f, p⟩ := B.pattern_of_obstructed ga oa
  by_cases other : ∃ b, B.Good b ∧ b ≠ a
  · right
    obtain ⟨b, gb, ba⟩ := other
    obtain ⟨mb, _, ob⟩ := all b gb
    obtain ⟨ρ, g, t⟩ := B.pattern_of_obstructed gb ob
    obtain ⟨v, hv, va, _, _, _, za, zb, _, _, safe⟩ :=
      double_repair p t ba.symm size (B.same_counts tail a) (B.same_counts tail b)
        (totals ((L.erase a).erase b) (original tail))
    have vm : v ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨va, hv⟩
    exact ⟨a, b, π v, ga, gb, ba.symm, ma, mb, (p.image_data vm).2, za, zb, safe⟩
  left
  have only : ∀ c, B.Good c → c = a := by
    intro c gc
    exact Classical.byContradiction (fun ne => other ⟨c, gc, ne⟩)
  have first : original tail a B.q a = true := by
    have miss := parity_missing absent
    unfold parity at miss
    simp [original, p.aq.symm, parity, miss]
  have total : B.D B.q a = (true ^^ totals (L.erase a) (original tail) B.q a) := by
    rw [sum, split_total ma, first]
  obtain ⟨b, eb, odd⟩ := other_odd_branch p (L.erase a) (original tail) total
  obtain ⟨ba, mb⟩ := nd.mem_erase_iff.mp eb
  obtain ⟨bm, bq⟩ := labels b mb
  have vm : b ∈ B.M.erase a := B.nd.mem_erase_iff.mpr ⟨ba, bm⟩
  obtain ⟨xa, xb, _, safe, _, ruled⟩ :=
    single_repair p only vm bq (Y := original tail b) (by simp [original]) odd
  exact ⟨a, b, π b, ga, only, ma, mb, ba, (p.image_data vm).2, xa, xb, safe, ruled⟩

end Bag
end Blockers
