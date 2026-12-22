import Std

/-!
Section 3 of R286. Coordinates of a face row are indexed by the *blockers*:
coordinate w means the color π(w). Thus the initial face part of row v is eᵥ,
and its h bit is true. R v w j is the parity of neighbors in branch j with
color π(w). The graph and the derivation of a blocking permutation are external.
All sums are over a complete duplicate-free enumeration of branch indices.
-/
namespace FaceSplit

variable {I V : Type}

/-- A vector of bits can also be the characteristic function of a selection. -/
abbrev Bits (I : Type) := I → Bool
def off : Bits I := fun _ => false
def on : Bits I := fun _ => true
def other (s : Bits I) : Bits I := fun i => !(s i)
def plus (s t : Bits I) : Bits I := fun i => s i ^^ t i
def one [DecidableEq I] (i : I) : Bits I := fun j => decide (j = i)

def dot : List I → Bits I → Bits I → Bool
  | [], _, _ => false
  | i :: js, r, s => (r i && s i) ^^ dot js r s

structure Branches (I : Type) where
  ids : List I
  unique : ids.Nodup
  cover : ∀ i, i ∈ ids
  size : 2 ≤ ids.length

def Proper (s : Bits I) : Prop :=
  (∃ i, s i = true) ∧ (∃ i, s i = false)

theorem complementary (s : Bits I) (i : I) :
    (s i && other s i) = false ∧ (s i || other s i) = true := by
  unfold other
  cases s i <;> decide

@[simp] theorem twice (s : Bits I) : other (other s) = s := by
  funext i
  simp [other]

theorem proper_other {s : Bits I} (hs : Proper s) : Proper (other s) := by
  obtain ⟨⟨i,hi⟩, ⟨j,hj⟩⟩ := hs
  exact ⟨⟨j, by simp [other,hj]⟩, ⟨i, by simp [other,hi]⟩⟩

@[simp] theorem dot_off (js : List I) (r : Bits I) : dot js r off = false := by
  induction js with
  | nil => rfl
  | cons i js ih => simp [dot, ih, off] at *

@[simp] theorem off_dot (js : List I) (s : Bits I) : dot js off s = false := by
  induction js with
  | nil => rfl
  | cons i js ih => simp [dot, ih, off] at *

theorem dot_plus (js : List I) (r s t : Bits I) :
    dot js r (plus s t) = (dot js r s ^^ dot js r t) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [dot, ih]
    change ((r i && (s i ^^ t i)) ^^ (dot js r s ^^ dot js r t)) = _
    rw [Bool.and_xor_distrib_left]
    rw [Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc (r i && t i),
      Bool.xor_comm (r i && t i) (dot js r s), Bool.xor_assoc]

theorem dot_other (js : List I) (r s : Bits I) :
    dot js r (other s) = (dot js r on ^^ dot js r s) := by
  have h : other s = plus on s := by funext i; simp [other, plus, on]
  rw [h, dot_plus]

variable [DecidableEq I]

private theorem dot_single (js : List I) (hn : js.Nodup) (r : Bits I) (i : I) :
    dot js r (one i) = if i ∈ js then r i else false := by
  induction js with
  | nil => simp [dot]
  | cons j js ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    rw [dot, ih ht]
    by_cases he : j = i
    · subst j
      simp [one,hj]
    · simp [one, he, Ne.symm he]

@[simp] theorem dot_one (J : Branches I) (r : Bits I) (i : I) :
    dot J.ids r (one i) = r i := by
  rw [dot_single _ J.unique, if_pos (J.cover i)]

omit [DecidableEq I] in
private theorem differ {p r : Bits I} (h : p ≠ r) : ∃ j, p j ≠ r j := by
  apply Classical.byContradiction
  intro hn
  exact h (funext fun j => Classical.byContradiction fun he => hn ⟨j, he⟩)

omit [DecidableEq I] in
private theorem proper_of_parities {js : List I} {p r s : Bits I}
    (hp : dot js p on = true) (hps : dot js p s = false)
    (hrs : dot js r s = true) : Proper s := by
  constructor
  · obtain ⟨i, hi⟩ := differ (p := s) (r := off) (by
      intro he; rw [he, dot_off] at hrs; contradiction)
    exact ⟨i, by simpa [off] using hi⟩
  · obtain ⟨i, hi⟩ := differ (p := s) (r := on) (by
      intro he; rw [he, hp] at hps; contradiction)
    exact ⟨i, by simpa [on] using hi⟩

/-- Over F₂, a second row r outside span(p) can be separated by at most
two coordinates. Only the parities, not the support size, are needed later. -/
theorem separate (J : Branches I) (p r : Bits I)
    (hp : dot J.ids p on = true) (hr : r ≠ off) (hne : r ≠ p) :
    ∃ s, Proper s ∧ dot J.ids p s = false ∧ dot J.ids r s = true := by
  suffices h : ∃ s, dot J.ids p s = false ∧ dot J.ids r s = true by
    obtain ⟨s, u, v⟩ := h
    exact ⟨s, proper_of_parities hp u v, u, v⟩
  obtain ⟨i,hi⟩ := differ hr
  have ri : r i = true := by simpa [off] using hi
  cases pi : p i with
  | false => exact ⟨one i, by simp [pi], by simp [ri]⟩
  | true =>
    obtain ⟨j, hj⟩ := differ hne
    cases rj : r j with
    | true =>
      have pj : p j = false := by simpa [rj] using Ne.symm hj
      exact ⟨one j, by simp [pj], by simp [rj]⟩
    | false =>
      have pj : p j = true := by simpa [rj] using Ne.symm hj
      exact ⟨plus (one i) (one j), by simp [dot_plus, pi, pj],
        by simp [dot_plus, ri, rj]⟩

/-- Section 3, distinct designated rows: both selected parities vanish. -/
theorem split_distinct (J : Branches I) (p q : Bits I)
    (hp : dot J.ids p on = true) (hq : dot J.ids q on = true) (hne : p ≠ q) :
    ∃ s, Proper s ∧ dot J.ids p s = false ∧ dot J.ids q (other s) = false := by
  have nz : q ≠ off := by intro h; rw [h, off_dot] at hq; contradiction
  obtain ⟨s, hs, u, v⟩ := separate J p q hp nz (Ne.symm hne)
  exact ⟨s, hs, u, by rw [dot_other, hq, v]; rfl⟩

/-- Section 3, a non-designated row outside span(p). -/
theorem split_extra (J : Branches I) (p r : Bits I)
    (hp : dot J.ids p on = true) (hr : r ≠ off) (hne : r ≠ p) :
    ∃ s, Proper s ∧ dot J.ids p s = true ∧ dot J.ids p (other s) = false ∧
      dot J.ids r (other s) = true := by
  obtain ⟨s, hs, u, v⟩ := separate J p r hp hr hne
  exact ⟨other s, proper_other hs, by rw [dot_other, hp, u]; rfl,
    by rw [twice,u], by rw [twice,v]⟩

/-- An odd row in dimension at least two has a nontrivial even selection. -/
theorem even_selection (J : Branches I) (p : Bits I) (hp : dot J.ids p on = true) :
    ∃ s, Proper s ∧ dot J.ids p s = false := by
  by_cases h : p = on
  · subst p
    obtain ⟨i,j,hij⟩ : ∃ i j : I, i ≠ j := by
      have hn := J.unique
      have hl := J.size
      generalize J.ids = ids at hn hl
      cases ids with
      | nil => simp_all
      | cons i js =>
        cases js with
        | nil => simp_all
        | cons j js =>
          simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          exact ⟨i,j,hn.1.1⟩
    have e : dot J.ids on (plus (one i) (one j)) = false := by
      rw [dot_plus, dot_one, dot_one]; rfl
    have u : dot J.ids (one i) (plus (one i) (one j)) = true := by
      rw [dot_plus, dot_one, dot_one]; simp [one,Ne.symm hij]
    exact ⟨_,proper_of_parities hp e u,e⟩
  · obtain ⟨i,hi⟩ := differ h
    have pi : p i = false := by simpa [on] using hi
    have e : dot J.ids p (one i) = false := by rw [dot_one,pi]
    have u : dot J.ids on (one i) = true := by rw [dot_one]; rfl
    exact ⟨_,proper_of_parities hp e u,e⟩

abbrev Table (V I : Type) := V → V → Bits I

/-- Rank-one case. Every entry vanishes on the selection, while all
designated entries are odd on its complement. -/
theorem split_degenerate (J : Branches I) (R : Table V I) (p : Bits I)
    (hp : dot J.ids p on = true) (diag : ∀ v, R v v = p)
    (span : ∀ v w, R v w = off ∨ R v w = p) :
    ∃ s, Proper s ∧ (∀ v w, dot J.ids (R v w) s = false) ∧
      (∀ v, dot J.ids (R v v) (other s) = true) := by
  obtain ⟨s,hs,e⟩ := even_selection J p hp
  refine ⟨s, hs, ?_, ?_⟩
  · intro v w
    rcases span v w with h | h
    · rw [h, off_dot]
    · rw [h,e]
  · intro v
    rw [diag, dot_other, hp,e]; rfl

variable [DecidableEq V]

/-- Face part of row v after replacing π(a) on s and π(b) on its complement.
The h bit is not needed here, since a face coordinate suffices. -/
def afterTwo (J : Branches I) (R : Table V I) (s : Bits I) (a b v w : V) : Bool :=
  (decide (v = w) ^^ (if w = a then dot J.ids (R v a) s else false)) ^^
    (if w = b then dot J.ids (R v b) (other s) else false)

def TwoSafe (J : Branches I) (R : Table V I) : Prop :=
  ∃ s, Proper s ∧ ∃ a b, a ≠ b ∧ ∀ v, ∃ w, afterTwo J R s a b v w = true

theorem safe_distinct (J : Branches I) (R : Table V I) (a b : V)
    (ha : dot J.ids (R a a) on = true) (hb : dot J.ids (R b b) on = true)
    (hne : R a a ≠ R b b) : TwoSafe J R := by
  have hab : a ≠ b := by intro h; subst b; exact hne rfl
  obtain ⟨s,hs,ea,eb⟩ := split_distinct J _ _ ha hb hne
  refine ⟨s,hs,a,b,hab,?_⟩
  intro v
  refine ⟨v,?_⟩
  by_cases hva : v = a
  · subst v; simp [afterTwo, ea, hab]
  by_cases hvb : v = b
  · subst v; simp [afterTwo, eb, hva]
  simp [afterTwo, hva, hvb]

theorem safe_extra (J : Branches I) (R : Table V I) (p : Bits I)
    (hp : dot J.ids p on = true) (diag : ∀ v, R v v = p)
    (a b : V) (nz : R a b ≠ off) (hne : R a b ≠ p) : TwoSafe J R := by
  have hab : a ≠ b := by intro h; subst b; exact hne (diag a)
  obtain ⟨s,hs,_,eb,u⟩ := split_extra J _ _ hp nz hne
  refine ⟨s,hs,a,b,hab,?_⟩
  intro v
  by_cases hva : v = a
  · subst v; exact ⟨b, by simp [afterTwo, hab, Ne.symm hab, u]⟩
  refine ⟨v,?_⟩
  by_cases hvb : v = b
  · subst v; simp [afterTwo, diag, eb, hva]
  simp [afterTwo, hva, hvb]

/-- After a selection on which all contributions vanish, a further local
swap may toggle h and x in some rows. x = none means that x is outside
the face. The geometric argument must supply a nonempty set of affected
rows. Only h and the original designated coordinate are tracked here. -/
def SwapSafe (J : Branches I) (R : Table V I) (s : Bits I)
    (affected : Bits V) (x : Option V) (b : V) : Prop :=
  ∀ v, let change := dot J.ids (R v b) (other s)
       ((true ^^ affected v) ^^ change) = true ∨
       ((true ^^ (if x = some v then affected v else false)) ^^
         (if v = b then change else false)) = true

omit [DecidableEq I] in
theorem repair_swap (J : Branches I) (R : Table V I) (s : Bits I)
    (oddRest : ∀ v, dot J.ids (R v v) (other s) = true)
    (affected : Bits V) (x : Option V) (hit : ∃ t, affected t = true) :
    ∃ b, SwapSafe J R s affected x b := by
  obtain ⟨t,ht⟩ := hit
  obtain ⟨b,hb,uniq⟩ : ∃ b, affected b = true ∧
      ∀ v, affected v = true → x = some v → v = b := by
    by_cases ex : ∃ v, affected v = true ∧ x = some v
    · obtain ⟨b,hb,hx⟩ := ex
      refine ⟨b,hb,?_⟩
      intro v _ hv
      exact Option.some.inj (hv.symm.trans hx)
    · exact ⟨t,ht,fun v hv hx => False.elim (ex ⟨v,hv,hx⟩)⟩
  refine ⟨b,?_⟩
  intro v
  by_cases he : v = b
  · subst v
    left
    simp [hb,oddRest]
  · right
    cases hv : affected v with
    | false => simp [he]
    | true =>
      have hx : x ≠ some v := fun e => he (uniq v hv e)
      simp [he,hx]

/-- Full branching-vector conclusion for Section 3. Either two distinct
face colors work on complementary nonempty groups, or there is a proper
nonempty group with zero contributions for every face color at every row.
In that case every nonempty pattern from the deepest-neighbor swap admits
one complementary replacement retaining a witness in every row. -/
theorem face_split [Nonempty V] (J : Branches I) (R : Table V I)
    (odd : ∀ v, dot J.ids (R v v) on = true) :
    TwoSafe J R ∨
    ∃ s, Proper s ∧ (∀ v w, dot J.ids (R v w) s = false) ∧
      (∀ v, dot J.ids (R v v) (other s) = true) ∧
      ∀ affected : Bits V, ∀ x : Option V, (∃ t, affected t = true) →
        ∃ b, SwapSafe J R s affected x b := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let p := R v₀ v₀
  have hp : dot J.ids p on = true := odd v₀
  by_cases diff : ∃ a, R a a ≠ p
  · obtain ⟨a,ha⟩ := diff
    exact Or.inl (safe_distinct J R a v₀ (odd a) (odd v₀) ha)
  have diag : ∀ v, R v v = p := fun v =>
    Classical.byContradiction fun e => diff ⟨v,e⟩
  by_cases ext : ∃ a b, R a b ≠ off ∧ R a b ≠ p
  · obtain ⟨a,b,nz,ne⟩ := ext
    exact Or.inl (safe_extra J R p hp diag a b nz ne)
  have span : ∀ v w, R v w = off ∨ R v w = p := by
    intro v w
    by_cases h : R v w = off
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun ne => ext ⟨v,w,h,ne⟩)
  obtain ⟨s,hs,e,u⟩ := split_degenerate J R p hp diag span
  exact Or.inr ⟨s,hs,e,u,repair_swap J R s u⟩

end FaceSplit
