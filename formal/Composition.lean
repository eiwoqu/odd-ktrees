import Bridge

/-!
The order of recursive calls (paper, §§2 and 8).

The type I indexes branch regions chosen from a fixed finite graph. This
module proves the induction *given* the local refinements. The local property
has no recursive solutions among its hypotheses or its witnesses.
-/
namespace KTreeGraph.Composition

open KTreeGraph.Separator

structure Full where
  face : List Nat
  tip : Nat

structure Zone (G : Graph) where
  boundary : List Nat
  inside : Nat → Bool
  separate : ∀ ⦃u v⦄, inside u = true → inside v = false → G.Adj u v → v ∈ boundary
  disjoint : ∀ u ∈ boundary, inside u = false
  full : Option Full

variable {G : Graph} {n : Nat} {c d : Coloring n} {I : Type}

/-- The definition is only called when the whole graph is properly coloured,
the boundary is good and the region omits h. -/
def exceptional (Z : Zone G) (c : Coloring n) (h : Fin n) : Prop :=
  ∃ b, Z.full = some b ∧ c b.tip ≠ h ∧ (∀ v ∈ b.face, c v ≠ h) ∧
    ¬OddAt G c b.tip ∧
    (∀ t ∈ b.face, ∃ v ∈ b.face,
      ¬OddAt G (replace c (fun u => Z.inside u && u != b.tip) (c t).val h) v) ∧
    (∀ u, Z.inside u = true → u ≠ b.tip → G.Adj u b.tip)

def goodOn (G : Graph) (c : Coloring n) (P : List Nat) :=
  ∀ v ∈ P, OddAt G c v

def permissible (Z : Zone G) (c : Coloring n) :=
  ∃ h : Fin n, (∀ v, Z.inside v = true → c v ≠ h) ∧ ¬exceptional Z c h

/-- The witness for a delayed call is structural, with no constraint on
the future values of parity rows. -/
def stable (Z : Zone G) (c : Coloring n) :=
  ∃ h : Fin n, (∀ v, Z.inside v = true → c v ≠ h) ∧
    ∀ b, Z.full = some b → ∃ v ∈ b.face, v ∈ Z.boundary ∧ c v = h

theorem stable.move {Z : Zone G} (st : stable Z c)
    (agree : ∀ v, Z.inside v = true ∨ v ∈ Z.boundary → d v = c v) :
    stable Z d := by
  obtain ⟨h, free, lock⟩ := st
  refine ⟨h, fun v hv => (agree v (.inl hv)) ▸ free v hv, ?_⟩
  intro b hb
  obtain ⟨v, hv, m, e⟩ := lock b hb
  exact ⟨v, hv, m, (agree v (.inr m)).trans e⟩

theorem stable.now {Z : Zone G} (st : stable Z c) : permissible Z c := by
  obtain ⟨h, free, lock⟩ := st
  refine ⟨h, free, ?_⟩
  rintro ⟨b, hb, _, absent, _⟩
  obtain ⟨v, hv, _, e⟩ := lock b hb
  exact absent v hv e

def Ready (Z : Zone G) (c : Coloring n) :=
  Proper G c ∧ goodOn G c Z.boundary ∧ permissible Z c

structure Result (Z : Zone G) (c d : Coloring n) : Prop where
  proper : Proper G d
  fixed : ∀ v, Z.inside v = false → d v = c v
  boundary : goodOn G d Z.boundary
  interior : ∀ v, Z.inside v = true → OddAt G d v

theorem transport (s : Simple G) {R : Nat → Prop} {M : List Nat}
    (sep : ∀ ⦃u v⦄, R u → ¬R v → G.Adj u v → v ∈ M)
    (fix : ∀ u, ¬R u → d u = c u) {v : Nat} (out : ¬R v)
    (off : v ∉ M) (odd : OddAt G c v) : OddAt G d v := by
  obtain ⟨i, hi⟩ := odd
  refine ⟨i, ?_⟩
  have eq : multiplicity G d v i = multiplicity G c v i := by
    apply List.countP_congr
    intro u _
    by_cases e : G.Adj v u
    · rw [fix u (fun h => off (sep h out (s.symm e)))]
    · change G.edge v u ≠ true at e
      simp [e]
  rw [eq, hi]

variable (Z : I → Zone G)
def covers (L : List I) (u : Nat) := ∃ i ∈ L, (Z i).inside u = true
def Apart (L : List I) :=
  L.Pairwise (fun i j => ∀ u, (Z i).inside u = true → (Z j).inside u = false)

def Ordered (c : Coloring n) : List I → Prop
  | [] => True
  | i :: L => permissible (Z i) c ∧ ∀ j ∈ L, stable (Z j) c

/-- Recolour the children in order. The first may be valid just now.
Every other input must survive changes to the shared boundary rows. -/
theorem siblings (s : Simple G) (M : List Nat) (L : List I)
    (common : ∀ i ∈ L, (Z i).boundary = M) (apart : Apart Z L)
    (p : Proper G c) (good : goodOn G c M) (order : Ordered Z c L)
    (solve : ∀ i ∈ L, ∀ e : Coloring n, Ready (Z i) e → ∃ f, Result (Z i) e f) :
    ∃ d : Coloring n, Proper G d ∧ goodOn G d M ∧
      (∀ u, ¬covers Z L u → d u = c u) ∧
      (∀ u, covers Z L u → OddAt G d u) := by
  induction L generalizing c with
  | nil =>
    exact ⟨c, p, good, fun _ _ => rfl, by simp [covers]⟩
  | cons i L ih =>
    have first := common i (.head _)
    obtain ⟨dis, tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨e, re⟩ := solve i (.head _) c ⟨p, by rw [first]; exact good, order.1⟩
    have rest (j : I) (hj : j ∈ L) : (Z j).boundary = M := common j (.tail _ hj)
    have move (j : I) (hj : j ∈ L) : stable (Z j) e := by
      apply (order.2 j hj).move
      intro v hv
      apply re.fixed
      rcases hv with hv | hv
      · exact Bool.eq_false_iff.mpr (fun hh => by rw [dis j hj v hh] at hv; contradiction)
      · rw [rest j hj, ← first] at hv
        exact (Z i).disjoint v hv
    have ordered : Ordered Z e L := by
      cases L with
      | nil => trivial
      | cons j N => exact ⟨(move j (.head _)).now, fun k hk => move k (.tail _ hk)⟩
    obtain ⟨d, pd, gd, fd, done⟩ :=
      ih rest tail re.proper (by rw [← first]; exact re.boundary) ordered
        (fun j hj => solve j (.tail _ hj))
    refine ⟨d, pd, gd, ?_, ?_⟩
    · intro u out
      exact (fd u (fun ⟨j,hj,h⟩ => out ⟨j,.tail _ hj,h⟩)).trans
        (re.fixed u (Bool.eq_false_iff.mpr (fun h => out ⟨i,.head _,h⟩)))
    · rintro u ⟨j, hj, hu⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · have out : ¬covers Z L u := by
          rintro ⟨j,hj,h⟩
          rw [dis j hj u hu] at h
          contradiction
        have off : u ∉ M := by
          intro m
          rw [← first] at m
          rw [(Z j).disjoint _ m] at hu
          contradiction
        refine transport s ?_ fd out off (re.interior u hu)
        rintro x y ⟨k,hk,hx⟩ no adj
        rw [← rest k hk]
        exact (Z k).separate hx (Bool.eq_false_iff.mpr (fun h => no ⟨k,hk,h⟩)) adj
      · exact done u ⟨j,hj,hu⟩
/-- A single, nonrecursive refinement. Only the front M and the vertices
outside the still pending child regions have to be good at this point. -/
structure Step (rank : I → Nat) (i : I) (c : Coloring n) where
  trial : Coloring n
  M : List Nat
  L : List I
  proper : Proper G trial
  fixed : ∀ u, (Z i).inside u = false → trial u = c u
  common : ∀ j ∈ L, (Z j).boundary = M
  apart : Apart Z L
  interior : ∀ j ∈ L, ∀ u, (Z j).inside u = true → (Z i).inside u = true
  smaller : ∀ j ∈ L, rank j < rank i
  front : goodOn G trial M
  complete : ∀ u, u ∈ (Z i).boundary ∨ (Z i).inside u = true →
    ¬ covers Z L u → OddAt G trial u
  order : Ordered Z trial L

theorem extend (s : Simple G) (rank : I → Nat)
    (localStep : ∀ i, ∀ e : Coloring n, Ready (Z i) e → Nonempty (Step Z rank i e))
    (i : I) (e : Coloring n) (hi : Ready (Z i) e) : ∃ d, Result (Z i) e d := by
  suffices ∀ b : Nat, ∀ i, rank i < b → ∀ e : Coloring n, Ready (Z i) e →
      ∃ d, Result (Z i) e d from this _ _ (Nat.lt_succ_self _) e hi
  intro b
  induction b with
  | zero => intro i lt; omega
  | succ b ih =>
    intro i lt c ready
    obtain ⟨step⟩ := localStep i c ready
    obtain ⟨d,p,good,fixed,done⟩ :=
      siblings Z s step.M step.L step.common step.apart step.proper step.front step.order
        (fun j hj => ih j (Nat.lt_of_lt_of_le (step.smaller j hj) (Nat.le_of_lt_succ lt)))
    have all (v : Nat) (m : v ∈ (Z i).boundary ∨ (Z i).inside v = true) : OddAt G d v := by
      by_cases front : v ∈ step.M
      · exact good v front
      by_cases h : covers Z step.L v
      · exact done v h
      refine transport s ?_ fixed h front (step.complete v m h)
      rintro x y ⟨j,hj,hx⟩ no adj
      rw [← step.common j hj]
      exact (Z j).separate hx (Bool.eq_false_iff.mpr (fun he => no ⟨j,hj,he⟩)) adj
    refine ⟨d,p,?_,fun u m => all u (.inl m),fun u m => all u (.inr m)⟩
    intro u out
    refine (fixed u ?_).trans (step.fixed u out)
    rintro ⟨j,hj,h⟩
    have := step.interior j hj u h
    simp [out] at this

/-- Closing a computation with one live branch from the root. This does
not assert the existence of the decomposition or of local refinements. -/
theorem at_root (s : Simple G) (rank : I → Nat)
    (localStep : ∀ i, ∀ e : Coloring n, Ready (Z i) e → Nonempty (Step Z rank i e))
    (i : I) (e : Coloring n) (ready : Ready (Z i) e)
    (arms : ∀ u ∈ G.verts, (Z i).inside u = false → u ∉ (Z i).boundary → OddAt G e u) :
    OddColorable G n := by
  obtain ⟨d,r⟩ := extend Z s rank localStep i e ready
  refine ⟨d, r.proper, ?_⟩
  intro u hu
  by_cases m : u ∈ (Z i).boundary
  · exact r.boundary u m
  cases h : (Z i).inside u with
  | true => exact r.interior u h
  | false =>
    exact transport (R := fun v => (Z i).inside v = true) s
      (fun _ _ hx hy adj => (Z i).separate hx (Bool.eq_false_iff.mpr hy) adj)
      (fun v no => r.fixed v (Bool.eq_false_iff.mpr no))
      (Bool.eq_false_iff.mp h) m (arms u hu h m)

end KTreeGraph.Composition
