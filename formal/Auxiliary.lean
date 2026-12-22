import Blockers

/-!
Algebra of R286 §7. Seats are named by their colours. The old bag consists
of h (seat a) and T, and the exceptional branch L has new seat β (seat q).
D counts neighbours among L's strict descendants, excluding q itself.
-/

namespace Auxiliary
open Blockers

def paint (H : Table) (h x : Nat) (e : Nat → Bool) : Table :=
  fun v => change (H v) h x (e v)

theorem paint_off {H : Table} {h x v : Nat} {e : Nat → Bool} (off : e v = false) :
    paint H h x e v = H v := by simp [paint, off, change]

theorem paint_away (H : Table) (e : Nat → Bool) (v : Nat) {i h x : Nat}
    (ih : i ≠ h) (ix : i ≠ x) : paint H h x e v i = H v i :=
  untouched _ _ ih ix

theorem off_pattern {V : List Nat} {H : Table} {x : Nat}
    (nd : V.Nodup) (nz : ∀ v ∈ V, H v ≠ zero)
    (bad : ∃ v ∈ V, ∀ y ∈ V, H v ≠ pair x y) :
    ∀ D, ¬ Blocked V V H D x := by
  intro D cover
  obtain ⟨π, _, m, g⟩ := blocker_matching nd rfl nz cover
  obtain ⟨v, hv, e⟩ := bad
  exact e _ (m.image _ hv) (g _ hv).2

structure State where
  T : List Nat
  h : Nat
  β : Nat
  H : Table
  D : Table
  nd : T.Nodup
  h_out : h ∉ T
  β_out : β ∉ T
  diff : β ≠ h
  nz : ∀ v ∈ T, H v ≠ zero
  a_nz : H h ≠ zero
  proper : ∀ v ∈ T, H v v = false
  q_zero : H β = zero
  q_split : ∀ x ∈ T, H β x = (true ^^ D β x)
  a_misses : ∀ x ∈ T, D h x = false
  blocked : Blocked T T H D h

namespace State
variable (s : State)

def M := s.h :: s.T
def face (r : Nat) := s.h :: s.T.erase r
def aux (x : Nat) (e : Nat → Bool) := paint s.H s.h x e
def repair (x z : Nat) (e : Nat → Bool) :=
  paint (s.aux x e) s.h z (fun v => s.D v z)

theorem ne_h {v : Nat} (hv : v ∈ s.T) : v ≠ s.h := fun he => s.h_out (he ▸ hv)
theorem ne_β {v : Nat} (hv : v ∈ s.T) : v ≠ s.β := fun he => s.β_out (he ▸ hv)

theorem q_odd {z : Nat} (hz : z ∈ s.T) : s.D s.β z = true := by
  have g := s.q_split z hz
  rw [s.q_zero] at g
  cases e : s.D s.β z
  · rw [e] at g
    contradiction
  · rfl

theorem q_repaired {x z : Nat} {e : Nat → Bool} (hz : z ∈ s.T) (eq : e s.β = false) :
    s.repair x z e s.β = pair s.h z ∧ s.repair x z e s.β ≠ zero := by
  have row : s.repair x z e s.β = pair s.h z := by
    unfold repair aux
    rw [paint, paint_off eq, s.q_zero]
    funext i
    simp [change, s.q_odd hz, zero]
  exact ⟨row, witnessed (row ▸ (pair_last (s.ne_h hz)) : s.repair x z e s.β z = true)⟩

theorem a_unchanged {x z : Nat} {e : Nat → Bool} (hz : z ∈ s.T) (ea : e s.h = false) :
    s.repair x z e s.h = s.H s.h := by
  unfold repair aux
  rw [paint_off (e := fun v => s.D v z) (v := s.h) (s.a_misses z hz), paint_off ea]

structure Pattern (π f : Nat → Nat) : Prop where
  m : Matching s.T s.T π f
  no_fix : ∀ v ∈ s.T, π v ≠ v
  row : ∀ v ∈ s.T, s.H v = pair s.h (π v)
  odd : ∀ v ∈ s.T, s.D v (π v) = true

theorem pattern : ∃ π f, s.Pattern π f := by
  obtain ⟨π, f, m, g⟩ := blocker_permutation s.nd s.h_out s.nz s.proper s.blocked
  exact ⟨π, f, m, fun v hv => (g v hv).1, fun v hv => (g v hv).2.1,
    fun v hv => (g v hv).2.2⟩

variable {s} {π f : Nat → Nat} {r x z v : Nat} {e : Nat → Bool}

theorem Pattern.bit (p : s.Pattern π f) (hv : v ∈ s.T) : s.H v (π v) = true := by
  rw [p.row v hv, pair_last (s.ne_h (p.m.image v hv))]

theorem Pattern.no_β (p : s.Pattern π f) (hv : v ∈ s.T) : s.H v s.β = false := by
  rw [p.row v hv, pair_other s.diff (s.ne_β (p.m.image v hv)).symm]

theorem Pattern.changed_β (p : s.Pattern π f) (hv : v ∈ s.T) (hz : z ∈ s.T) :
    s.repair s.β z e v s.β = e v := by
  unfold repair aux
  rw [paint_away _ _ _ s.diff (s.ne_β hz).symm]
  cases ev : e v <;> simp [paint, change, ev, p.no_β hv, pair_last s.diff]

theorem Pattern.keep (p : s.Pattern π f) (hv : v ∈ s.T)
    (nx : π v ≠ x) (nz : π v ≠ z) : s.repair x z e v (π v) = true := by
  have nh := s.ne_h (p.m.image _ hv)
  unfold repair aux
  rw [paint_away _ _ _ nh nz, paint_away _ _ _ nh nx, p.bit hv]

/-- Full support requires avoiding f(r). A third distinct seat exists
without any bound on the size of the colour palette. -/
theorem Pattern.choose (p : s.Pattern π f) (size : 3 ≤ s.T.length)
    (some : ∃ v ∈ s.T, e v = true) :
    ∃ v ∈ s.T, e v = true ∧
      ((∃ w ∈ s.T.erase r, e w = false) ∨ (v ≠ f r ∧ π v ≠ r)) := by
  by_cases gap : ∃ w ∈ s.T.erase r, e w = false
  · obtain ⟨u, hu, eu⟩ := some
    exact ⟨u, hu, eu, .inl gap⟩
  have third : ∃ v ∈ s.T, v ≠ r ∧ v ≠ f r := by
    apply Classical.byContradiction
    intro no
    have sub : s.T ⊆ [r, f r] := by
      intro v hv
      by_cases vr : v = r
      · simp [vr]
      by_cases vf : v = f r
      · simp [vf]
      exact (no ⟨v, hv, vr, vf⟩).elim
    have le := s.nd.length_le_of_subset sub
    change s.T.length ≤ 2 at le
    omega
  obtain ⟨u, hu, ur, uf⟩ := third
  have on : e u = true := by
    cases eu : e u
    · exact (gap ⟨u, s.nd.mem_erase_iff.mpr ⟨ur, hu⟩, eu⟩).elim
    · rfl
  have nr : π u ≠ r := fun h => uf ((p.m.left u hu).symm.trans (congrArg f h))
  exact ⟨u, hu, on, .inr ⟨uf, nr⟩⟩


theorem face_sub (s : State) (r : Nat) : s.face r ⊆ s.M := by
  intro v hv
  rcases List.mem_cons.mp hv with hs | ht
  · exact List.mem_cons.mpr (.inl hs)
  exact List.mem_cons_of_mem _ (s.nd.mem_erase_iff.mp ht).2

theorem face_nd (s : State) (r : Nat) : (s.face r).Nodup :=
  List.nodup_cons.mpr ⟨fun m => s.h_out (s.nd.mem_erase_iff.mp m).2, s.nd.erase r⟩

theorem face_out (s : State) (hr : r ∈ s.T) {y : Nat} (hy : y ∈ s.face r) :
    y ≠ r ∧ y ≠ s.β := by
  rcases List.mem_cons.mp hy with eq | ht
  · subst y
    exact ⟨(s.ne_h hr).symm, s.diff.symm⟩
  obtain ⟨nr, m⟩ := s.nd.mem_erase_iff.mp ht
  exact ⟨nr, s.ne_β m⟩

/-- First change. The auxiliary β-count is e. The omitted seat r,
seat a, and the new vertex q see no changed neighbour in that branch.
The conclusion excludes full blocking on its face for *any* future counts. -/
theorem first_change (s : State) (size : 3 ≤ s.T.length)
    (hr : r ∈ s.T) (er : e r = false) (ea : e s.h = false) (eq : e s.β = false)
    (some : ∃ v ∈ s.T, e v = true) :
    ∃ v ∈ s.T, e v = true ∧ v ≠ r ∧ ∃ z ∈ s.T,
      s.H v = pair s.h z ∧ s.repair s.β z e s.h = s.H s.h ∧
      s.repair s.β z e s.β = pair s.h z ∧ s.repair s.β z e s.β ≠ zero ∧
      (∀ u ∈ s.M, s.repair s.β z e u ≠ zero) ∧
      ∀ D', ¬ Blocked (s.face r) (s.face r) (s.repair s.β z e) D' s.β := by
  obtain ⟨π, f, p⟩ := s.pattern
  obtain ⟨u, hu, eu, cases⟩ := p.choose (r := r) size some
  have ur : u ≠ r := by
    intro he
    rw [he, er] at eu
    contradiction
  have hz := p.m.image _ hu
  have aq := s.a_unchanged (x := s.β) hz ea
  have q := s.q_repaired (x := s.β) hz eq
  have safe (v : Nat) (hv : v ∈ s.M) : s.repair s.β (π u) e v ≠ zero := by
    rcases List.mem_cons.mp hv with va | vt
    · subst v
      rw [aq]
      exact s.a_nz
    by_cases vu : v = u
    · subst v
      exact witnessed ((p.changed_β hu hz).trans eu)
    have ne : π v ≠ π u := fun h => vu (p.m.injective vt hu h)
    exact witnessed (p.keep vt (s.ne_β (p.m.image _ vt)) ne)
  refine ⟨u, hu, eu, ur, π u, hz, p.row _ hu, aq, q.1, q.2, safe,
    off_pattern (s.face_nd r) (fun w hw => safe _ (s.face_sub r hw)) ?_⟩
  rcases cases with ⟨w, wm, ew⟩ | ⟨_, nr⟩
  · have wt := (s.nd.mem_erase_iff.mp wm).2
    refine ⟨w, List.mem_cons_of_mem _ wm, ?_⟩
    intro y hy row
    have miss := (p.changed_β wt hz).trans ew
    rw [row, pair_first (s.face_out hr hy).2.symm] at miss
    contradiction
  have fm := p.m.preimage _ hr
  have fr := p.m.right _ hr
  have ne : f r ≠ r := by
    intro h
    exact p.no_fix _ fm (fr.trans h.symm)
  have mf : f r ∈ s.T.erase r := s.nd.mem_erase_iff.mpr ⟨ne, fm⟩
  refine ⟨f r, List.mem_cons_of_mem _ mf, ?_⟩
  intro y hy row
  have ne' : π (f r) ≠ π u := fun h => nr (h.symm.trans fr)
  have keep := p.keep (e := e) fm (s.ne_β (p.m.image _ fm)) ne'
  rw [fr, row, pair_other (s.ne_β hr) (s.face_out hr hy).1.symm] at keep
  contradiction


theorem Pattern.lost_h (p : s.Pattern π f) (hv : v ∈ s.T)
    (nx : x ≠ s.h) (on : e v = true) : s.aux x e v s.h = false := by
  have old : s.H v s.h = true := by
    rw [p.row v hv, pair_first (s.ne_h (p.m.image v hv)).symm]
  simp [aux, paint, change, on, old, pair_first nx.symm]

/-- Second change. If no old row vanishes, L cannot satisfy (1), and
its new vertex is left to the recursive call. Otherwise the unique zero
is at the inverse image of x, and the simultaneous change in L fixes q. -/
theorem second_change (s : State) (nx : x ≠ s.h) (ea : e s.h = false)
    (eq : e s.β = false) (some : ∃ v ∈ s.T, e v = true) :
    ((∀ v ∈ s.M, s.aux x e v ≠ zero) ∧ s.aux x e s.h = s.H s.h ∧
      ∀ D', ¬ Blocked s.T s.T (s.aux x e) D' s.h) ∨
    (x ∈ s.T ∧ (∃ u ∈ s.T, ∀ v ∈ s.T, s.aux x e v = zero ↔ v = u) ∧
      s.repair x x e s.h = s.H s.h ∧
      s.repair x x e s.β = pair s.h x ∧ s.repair x x e s.β ≠ zero ∧
      ∀ v ∈ s.M, s.repair x x e v ≠ zero) := by
  obtain ⟨π, f, p⟩ := s.pattern
  by_cases killed : ∃ u ∈ s.T, s.aux x e u = zero
  · right
    obtain ⟨u, hu, dead⟩ := killed
    have at_x (v : Nat) (hv : v ∈ s.T) (hz : s.aux x e v = zero) : π v = x :=
      pair_cancel ((p.row v hv).symm.trans ((blocked_iff (s.nz v hv)).mp hz).2)
    have ux := at_x u hu dead
    have xm := p.m.image _ hu
    rw [ux] at xm
    have aq := s.a_unchanged (x := x) xm ea
    have q := s.q_repaired (x := x) xm eq
    refine ⟨xm, ⟨u, hu, ?_⟩, aq, q.1, q.2, ?_⟩
    · intro v hv
      exact ⟨fun h => p.m.injective hv hu ((at_x v hv h).trans ux.symm), fun h => h.symm ▸ dead⟩
    intro v hv
    rcases List.mem_cons.mp hv with va | vt
    · subst v
      rw [aq]
      exact s.a_nz
    by_cases vu : v = u
    · subst v
      have odd := p.odd u hu
      rw [ux] at odd
      apply witnessed (x := x)
      simp [repair, paint, dead, change, odd, zero, pair_last nx]
    have ne : π v ≠ x := fun he => vu (p.m.injective vt hu (he.trans ux.symm))
    exact witnessed (p.keep vt ne ne)
  left
  have safe (v : Nat) (hv : v ∈ s.T) : s.aux x e v ≠ zero := fun h => killed ⟨v, hv, h⟩
  have a : s.aux x e s.h = s.H s.h := paint_off ea
  refine ⟨?_, a, off_pattern s.nd safe ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with va | vt
    · subst v
      rw [a]
      exact s.a_nz
    exact safe v vt
  obtain ⟨u, hu, on⟩ := some
  refine ⟨u, hu, ?_⟩
  intro y hy row
  have miss := p.lost_h hu nx on
  rw [row, pair_first (s.ne_h hy).symm] at miss
  contradiction

end State

/-! §7.2. A list indexes auxiliary directions. At d, the extra true bit
is contributed by q in L. The properness and locality of the branch swaps
are graph-theoretic inputs, represented by their row increments here. -/

def parity (L : List Nat) (b : Nat → Bool) := L.foldr (fun r p => b r ^^ p) false

theorem all_even {L : List Nat} {b : Nat → Bool} (hb : ∀ r ∈ L, b r = false) :
    parity L b = false := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    have e := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    unfold parity at e ⊢
    rw [List.foldr_cons, hb r (List.mem_cons_self ..), e]
    rfl

theorem odd_some {L : List Nat} {b : Nat → Bool} (odd : parity L b = true) :
    ∃ r ∈ L, b r = true := by
  apply Classical.byContradiction
  intro none
  have ev : ∀ r ∈ L, b r = false := by
    intro r hr
    cases e : b r
    · rfl
    exact (none ⟨r, hr, e⟩).elim
  rw [all_even ev] at odd
  contradiction

/-- If the baseline is still blocked, some branch contributes odd β-count
at d. The counts at a, q, r can then be checked for first_change. -/
theorem baseline_branch (s : State) {d : Nat} (hd : d ∈ s.T)
    (L : List Nat) (b : Nat → Bool)
    (split : s.H d s.β = (true ^^ parity L b)) : ∃ r ∈ L, b r = true := by
  obtain ⟨_, _, p⟩ := s.pattern
  rw [p.no_β hd] at split
  apply odd_some
  cases h : parity L b
  · rw [h] at split
    contradiction
  rfl

theorem parent_swap {d β : Nat} (db : d ≠ β) (u w : Bool) :
    change zero d β (u ^^ w) = zero ↔ u = w := by
  have nonzero : change zero d β true ≠ zero := by
    apply witnessed (x := d)
    simp [change, zero, pair_first db]
  cases u <;> cases w <;> simp [nonzero, show change zero d β false = zero from rfl]

/-- Exclusion of an extra colour in a row forced by full blocking. -/
theorem outside_off {T : List Nat} {h β d : Nat} {H D : Table}
    (nd : T.Nodup) (out : β ∉ T) (bh : β ≠ h) (hd : d ∈ T)
    (nz : ∀ v ∈ T, H v ≠ zero) (bl : Blocked T T H D h) : H d β = false := by
  obtain ⟨π, _, m, g⟩ := blocker_matching nd rfl nz bl
  have ne : β ≠ π d := fun e => out (e.symm ▸ m.image _ hd)
  rw [(g _ hd).2, pair_other bh ne]

theorem outside_on {T : List Nat} {h β d : Nat} {H : Table}
    (out : β ∉ T) (bh : β ≠ h) (hd : d ∈ T) (bit : H d β = true) :
    ∃ v ∈ T, ∀ y ∈ T, H v ≠ pair h y := by
  refine ⟨d, hd, ?_⟩
  intro y hy row
  have ne : β ≠ y := fun e => out (e.symm ▸ hy)
  rw [row, pair_other bh ne] at bit
  contradiction

theorem toggled {H : Table} {β r d : Nat} {e : Nat → Bool} (br : β ≠ r) :
    paint H β r e d β = (H d β ^^ e d) := by
  cases g : e d <;> simp [paint, change, g, pair_first br]

theorem two_on_zero {h β r t : Nat} {H : Table} {e g : Nat → Bool}
    (base : H h = zero) (first : e h = true) (second : g h = true) :
    paint (paint H β r e) β t g h = pair r t := by
  funext i
  simp [paint, change, base, first, second, zero, pair]
  cases decide (i = β) <;> cases decide (i = r) <;> cases decide (i = t) <;> rfl

/-- With two distinct auxiliary directions, suppose each single change
still gives full blocking and the untouched directions contribute evenly.
The double change then protects the bag and obstructs equation (4). -/
theorem two_directions {T L : List Nat} {d β h r t : Nat} {H : Table}
    (nd : T.Nodup) (out : β ∉ T) (bh : β ≠ h)
    (hd : d ∈ T) (hr : r ∈ T) (ht : t ∈ T) (rt : r ≠ t) (hout : h ∉ T)
    (base : H h = zero) (keep : ∀ v ∈ T, H v h = true)
    (b : Nat → Bool) (split : H d β = (true ^^ parity L b))
    (evenR : ∀ j ∈ L, j ≠ r → b j = false) (evenT : ∀ j ∈ L, j ≠ t → b j = false)
    (e g : Nat → Bool) (first : e h = true) (second : g h = true)
    {D E : Table} (blR : Blocked T T (paint H β r e) D h)
    (blT : Blocked T T (paint H β t g) E h) :
    let F := paint (paint H β r e) β t g
    F h = pair r t ∧ F d β = true ∧ (∀ v ∈ h :: T, F v ≠ zero) ∧
      ∀ D', ¬ Blocked T T F D' h := by
  have br : β ≠ r := fun x => out (x.symm ▸ hr)
  have bt : β ≠ t := fun x => out (x.symm ▸ ht)
  have nr : h ≠ r := fun x => hout (x.symm ▸ hr)
  have nt : h ≠ t := fun x => hout (x.symm ▸ ht)
  have ev (j : Nat) (hj : j ∈ L) : b j = false := by
    by_cases jr : j = r
    · subst j
      exact evenT r hj rt
    exact evenR j hj jr
  rw [all_even ev] at split
  have d0 : H d β = true := split
  have kr (v : Nat) (hv : v ∈ T) : paint H β r e v h = true :=
    (paint_away _ _ _ bh.symm nr).trans (keep v hv)
  have kt (v : Nat) (hv : v ∈ T) : paint H β t g v h = true :=
    (paint_away _ _ _ bh.symm nt).trans (keep v hv)
  have dr := outside_off nd out bh hd (fun v hv => witnessed (kr v hv)) blR
  have dt := outside_off nd out bh hd (fun v hv => witnessed (kt v hv)) blT
  have bit : paint (paint H β r e) β t g d β = true := by
    rw [toggled bt, dr]
    rw [toggled bt, d0] at dt
    cases j : g d <;> rw [j] at dt <;> first | rfl | contradiction
  have a := two_on_zero (β := β) (r := r) (t := t) base first second
  have nz (v : Nat) (hv : v ∈ T) : paint (paint H β r e) β t g v ≠ zero :=
    witnessed ((paint_away _ _ _ bh.symm nt).trans (kr v hv))
  refine ⟨a, bit, ?_, off_pattern nd nz (outside_on out bh hd bit)⟩
  intro v hv
  rcases List.mem_cons.mp hv with va | vt
  · subst v
    rw [a]
    exact witnessed (pair_first rt)
  exact nz v vt


/-! §7.3. One auxiliary branch. A lists the colours at its vertices
adjacent to a. The list U below indexes neighbours of d outside A. -/

/-- Compare the two coordinates at a. The old bag contributes a single d
and no β; the two parent-side parities coincide. -/
theorem sole_direction_count {d β : Nat} {u w : Bool} {aRow : Row}
    (A : List Nat) (base : aRow = zero) (parent : u = w) (absent : β ∉ A)
    (d_split : aRow d = (true ^^ u ^^ Blockers.Bag.parity A d))
    (β_split : aRow β = (w ^^ Blockers.Bag.parity A β)) :
    Blockers.Bag.parity A d = true ∧ d ∈ A := by
  rw [base, Blockers.Bag.parity_missing absent] at β_split
  have even : w = false := by simpa [zero] using β_split.symm
  rw [base, parent, even] at d_split
  have odd : Blockers.Bag.parity A d = true := by
    cases j : Blockers.Bag.parity A d
    · rw [j] at d_split
      contradiction
    rfl
  refine ⟨odd, ?_⟩
  apply Classical.byContradiction
  intro no
  rw [Blockers.Bag.parity_missing no] at odd
  contradiction

/-- The single change at an original d-coloured vertex misses d.
The single change at the branch root directly toggles the β coordinate
at d; any correction comes from neighbours indexed by U. -/
theorem beyond_neighbour {T : List Nat} {d β h r : Nat} {H D E : Table}
    (nd : T.Nodup) (out : β ∉ T) (bh : β ≠ h) (hout : h ∉ T)
    (hd : d ∈ T) (hr : r ∈ T) (keep : ∀ v ∈ T, H v h = true)
    (e g : Nat → Bool) (miss : e d = false)
    (U : List Nat) (b : Nat → Bool) (split : g d = (true ^^ parity U b))
    (blD : Blocked T T (paint H β d e) D h)
    (blR : Blocked T T (paint H β r g) E h) :
    H d β = false ∧ ∃ u ∈ U, b u = true := by
  have br : β ≠ r := fun x => out (x.symm ▸ hr)
  have nr : h ≠ r := fun x => hout (x.symm ▸ hr)
  have nh : h ≠ d := fun x => hout (x.symm ▸ hd)
  have kd (v : Nat) (hv : v ∈ T) : paint H β d e v h = true :=
    (paint_away _ _ _ bh.symm nh).trans (keep v hv)
  have kr (v : Nat) (hv : v ∈ T) : paint H β r g v h = true :=
    (paint_away _ _ _ bh.symm nr).trans (keep v hv)
  have dd := outside_off nd out bh hd (fun v hv => witnessed (kd v hv)) blD
  have dr := outside_off nd out bh hd (fun v hv => witnessed (kr v hv)) blR
  rw [paint_off miss] at dd
  rw [toggled br, dd, split] at dr
  refine ⟨dd, odd_some ?_⟩
  cases j : parity U b
  · rw [j] at dr
    contradiction
  rfl

/-- Moving all the original d neighbours of a to β restores a.
The changed vertices are counted with multiplicity. -/
theorem restore_a {d β : Nat} {A : List Nat} (ne : d ≠ β)
    (odd : Blockers.Bag.parity A d = true) :
    change zero β d (Blockers.Bag.parity A d) = pair β d ∧
    change zero β d (Blockers.Bag.parity A d) ≠ zero := by
  rw [odd]
  have row : change zero β d true = pair β d := by
    funext i
    simp [change, zero]
  rw [row]
  exact ⟨rfl, witnessed (pair_last ne)⟩

/-- If the remaining d-to-h replacements do not affect any old seat,
the exceptional state survives intact. A subsequent local x/h swap
that touches d oddly then has the support required by second_change. -/
theorem fallback (s : State) {d x : Nat} {e g : Nat → Bool}
    (hd : d ∈ s.T) (nx : x ≠ s.h) (ea : e s.h = false) (eq : e s.β = false)
    (ga : g s.h = false) (gq : g s.β = false) (touch : g d = true) :
    (∃ v ∈ s.T, e v = true) ∨
    ((∀ v ∈ s.M, s.aux d e v = s.H v) ∧ s.aux d e s.β = s.H s.β ∧
     (∀ v ∈ s.M, paint (s.aux d e) s.h x g v = s.aux x g v) ∧
     (((∀ v ∈ s.M, s.aux x g v ≠ zero) ∧
       ∀ D', ¬ Blocked s.T s.T (s.aux x g) D' s.h) ∨
      (x ∈ s.T ∧ s.repair x x g s.β ≠ zero ∧ ∀ v ∈ s.M, s.repair x x g v ≠ zero))) := by
  by_cases hit : ∃ v ∈ s.T, e v = true
  · exact .inl hit
  right
  have same (v : Nat) (hv : v ∈ s.M) : s.aux d e v = s.H v := by
    apply paint_off
    rcases List.mem_cons.mp hv with va | vt
    · subst v
      exact ea
    cases ev : e v
    · rfl
    exact (hit ⟨v, vt, ev⟩).elim
  refine ⟨same, paint_off eq, ?_, ?_⟩
  · intro v hv
    rw [paint, same v hv]
    rfl
  rcases s.second_change nx ga gq ⟨d, hd, touch⟩ with a | b
  · exact .inl ⟨a.1, a.2.2⟩
  exact .inr ⟨b.1, b.2.2.2.2.1, b.2.2.2.2.2⟩

end Auxiliary
