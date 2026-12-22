import Baseline
import FindHit

/-!
Section 7, two auxiliary branches. The single changes are made on the
same reference colouring and are then combined on disjoint components.
-/

namespace KTreeGraph.GoodBag.Layout
open Composition Separator Blockers FullBag
variable {k n u v : Nat} {G : Graph} {I : Type} {Z : I → Zone G}
    {rank : I → Nat} {i j l m : I} {c f g d : Coloring n} {h : Fin n}
    {b : Full} {s : GoodBag.Layout Z rank i}

private theorem even_union (s : GoodBag.Layout Z rank i) (L : List I) (nd : L.Nodup)
    (sub : L ⊆ s.L) {x : Nat}
    (even : ∀ t ∈ L, region G f (Z t).inside s.q x = false) :
    region G f (fun y => L.any fun t => (Z t).inside y) s.q x = false := by
  induction L with
  | nil => exact parity_of_false (by simp)
  | cons t L ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    have tail := ih nd' (fun _ m => sub (.tail t m)) (fun _ m => even _ (.tail t m))
    let R := fun y => L.any fun l => (Z l).inside y
    have union (y : Nat) :
        (((t :: L).any fun l => (Z l).inside y) && G.edge s.q y && decide ((f y).val = x)) =
        (((Z t).inside y && G.edge s.q y && decide ((f y).val = x)) ^^
        (R y && G.edge s.q y && decide ((f y).val = x))) := by
      cases a : (Z t).inside y
      · simp [a, R]
      have off : R y = false := by
        apply Bool.eq_false_iff.mpr
        intro z
        obtain ⟨w, mw, inn⟩ := List.any_eq_true.mp z
        exact Bool.eq_false_iff.mp (s.separate t (sub (.head _)) w (sub (.tail _ mw))
          (fun eq => no (eq.symm ▸ mw)) _ a) inn
      simp only [List.any_cons, a, Bool.true_or, Bool.true_and, off, Bool.false_and,
        Bool.xor_false]
    unfold region at *
    rw [funext union, parity_xor, even t (.head _), tail]
    rfl

/-- With even auxiliary counts the unique contribution is the tip of
the exceptional branch. This identity holds independently of its rows. -/
theorem Obstacle.beta_sum (o : s.Obstacle c h j b)
    (front : ∀ v ∈ s.q :: s.T, f v = c v)
    (main : ∀ u, (Z j).inside u = true → f u = c u)
    (even : ∀ l ∈ s.L, l ≠ j → region G f (Z l).inside s.q (c b.tip).val = false) :
    row G f s.q (c b.tip).val = true := by
  classical
  let L := s.L.erase j
  let R := fun y => L.any fun l => (Z l).inside y
  have mem (l) : l ∈ L ↔ l ≠ j ∧ l ∈ s.L := s.nd.mem_erase_iff
  have off : region G f R s.q (c b.tip).val = false :=
    even_union s L (s.nd.erase _) (fun _ m => ((mem _).mp m).2)
      (fun l m => even l ((mem l).mp m).2 ((mem l).mp m).1)
  have adj := o.sg.symm (o.geom.joined s.q (s.qface o.sg o.has o.full))
  have single : parity G.verts (fun u => u == b.tip) = true := by
    unfold parity
    rw [← List.count_eq_countP, o.sg.nodup.count, if_pos (o.sg.ends adj).2.1]
    rfl
  have eq (y) : (G.edge s.q y && decide ((f y).val = (c b.tip).val)) =
      ((y == b.tip) ^^ (R y && G.edge s.q y && decide ((f y).val = (c b.tip).val))) := by
    by_cases yt : y = b.tip
    · subst y
      have no : R b.tip = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨l, ml, ins⟩ := List.any_eq_true.mp h
        obtain ⟨ne, mn⟩ := (mem _).mp ml
        exact Bool.eq_false_iff.mp (s.separate j o.has l mn ne.symm _ o.geom.tip) ins
      change G.edge s.q b.tip = true at adj
      simp [no, adj, main _ o.geom.tip]
    have away : (y == b.tip) = false := by simp [yt]
    cases ry : R y with
    | true => simp [away]
    | false =>
      have no : ¬(G.edge s.q y = true ∧ (f y).val = (c b.tip).val) := by
        rintro ⟨edge, col⟩
        have color := Fin.ext col
        cases hy : strict (Z i) s.q y with
        | false =>
          have my := (s.geo.old o.sg _).mp ⟨edge,hy⟩
          exact o.bag_ne _ (.tail _ my) ((front y (.tail _ my)).symm.trans color)
        | true =>
          obtain ⟨l, ml, ins⟩ := s.cover y hy
          by_cases lj : l = j
          · subst l
            exact o.pr (o.properties.2.2.2 y ins yt) ((main _ ins).symm.trans color)
          exact Bool.eq_false_iff.mp ry (List.any_eq_true.mpr ⟨l,(mem _).mpr ⟨lj,ml⟩,ins⟩)
      simp [away]
      exact fun e col => no ⟨e,col⟩
  unfold region at off
  unfold row
  rw [funext eq, parity_xor, single, off]
  rfl

theorem Obstacle.beta_base (o : s.Obstacle c h j b) (r : Reference s c h j b f)
    (even : ∀ l ∈ s.L, l ≠ j → region G f (Z l).inside s.q (c b.tip).val = false) :
    row G f s.q (c b.tip).val = true := o.beta_sum r.front (r.main o.has) even

private theorem lost_odd (sg : Simple G) (blank : row G f v = zero) (vu : G.Adj v u)
    (changed : g u ≠ f u)
    (keep : ∀ y, G.Adj v y → y ≠ u → (g y = f u ↔ f y = f u)) : OddAt G g v := by
  have lost := LocalRepair.loses_one sg vu changed keep
  have no : ¬ multiplicity G f v (f u) % 2 = 1 := by
    rw [← row_at, blank]
    simp [zero]
  exact ⟨f u, by omega⟩

private theorem outside_child (s : GoodBag.Layout Z rank i)
    (ml : l ∈ s.L) (y : Nat) (out : (Z i).inside y = false) :
    (Z l).inside y = false := Bool.eq_false_iff.mpr fun m =>
  Bool.eq_false_iff.mp out (Bool.and_eq_true .. |>.mp (s.inside _ ml _ m)).1

namespace Reference
variable (r : Reference s c h j b f)
include r

theorem fixed_outer (y : Nat) (out : (Z i).inside y = false) : f y = c y :=
  r.fixed _ fun _ m _ => outside_child s m _ out

variable (o : s.Obstacle c h j b)
include o

private theorem untouched (no : ¬ Nonempty (Step Z rank i c))
    (size : 3 ≤ b.face.length) (obs : s.Obstacle g h j b)
    (fixed : ∀ y, (Z i).inside y = false → g y = c y)
    (tip : g b.tip = c b.tip)
    (mm : m ∈ s.L) (mj : m ≠ j) (same : ∀ y, (Z m).inside y = true → g y = f y) :
    region G f (Z m).inside s.q (c b.tip).val = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  apply no
  apply Step.back fixed
  apply obs.changeI mm mj size
  · intro y my ay
    rw [same _ my, tip]
    exact r.avoid _ mm mj y my ay
  refine ⟨s.q, s.qface o.sg o.has o.full, ?_⟩
  rw [tip]
  suffices region G g (Z m).inside s.q (c b.tip).val =
      region G f (Z m).inside s.q (c b.tip).val from this.trans hit
  unfold region
  congr 1
  funext y
  cases hv : (Z m).inside y with
  | false => simp
  | true => rw [same _ hv]

/-- A good reference row already closes the step by Change I. -/
theorem baseline_good (size : 3 ≤ b.face.length) (odd : OddAt G f (s.drop j)) :
    Nonempty (Step Z rank i c) := by
  rcases o.retry r.proper r.fixed_outer r.free odd with st | obs
  · exact st
  apply Step.back r.fixed_outer
  apply obs.resolve size
  intro l ml lj v mv av
  rw [r.main o.has _ o.geom.tip]
  exact r.avoid l ml lj v mv av

private theorem individual (tree : KTree k G) (size : 3 ≤ b.face.length)
    (blank : row G f (s.drop j) = zero) (no : ¬ Nonempty (Step Z rank i c))
    (ml : l ∈ s.L) (lj : l ≠ j) :
    ∃ (u : Nat) (g : Coloring n), (Z l).inside u = true ∧ G.Adj (s.drop j) u ∧
      f u = c (s.drop l) ∧ Trial s f h j l (c b.tip) u g ∧
      row G g s.q (c b.tip).val = false ∧
      ∀ m ∈ s.L, m ≠ j → m ≠ l → region G f (Z m).inside s.q (c b.tip).val = false := by
  obtain ⟨u, hu, eq, adj⟩ := r.first l ml lj
  have au := adj (s.drop j) (.tail _ (s.seat _ o.has))
    (fun e => lj (s.unique l ml j o.has e.symm))
  obtain ⟨g, t⟩ := r.trial o tree ml lj hu au
  have changed : g u ≠ f u := by rw [t.chosen]; exact (r.avoid _ ml lj _ hu au).symm
  have odd := lost_odd o.sg blank au changed (fun y ay ne => by rw [t.only y ay ne])
  have fixed (v) (out : (Z i).inside v = false) : g v = c v :=
    (t.fixed _ (outside_child s ml _ out)).trans (r.fixed_outer v out)
  have tip := (t.fixed _ (s.separate _ o.has _ ml lj.symm _ o.geom.tip)).trans
    (r.main o.has _ o.geom.tip)
  have obs := (o.retry t.proper fixed t.free odd).resolve_left no
  have bit := obs.beta_false s.q (s.qface o.sg o.has o.full)
  rw [tip] at bit
  refine ⟨u, g, hu, au, eq, t, bit, ?_⟩
  intro m mm mj lm
  exact r.untouched o no size obs fixed tip mm mj
    (fun y my => t.fixed _ (s.separate _ mm _ ml lm y my))

/-- Two distinct auxiliary branches suffice. Each single trial
isolates the parity of the other branch. The two modifications can
then be applied together since their interiors are separated. -/
theorem multi (tree : KTree k G) (size : 3 ≤ b.face.length)
    (blank : row G f (s.drop j) = zero)
    (ml : l ∈ s.L) (lj : l ≠ j) (mm : m ∈ s.L) (mj : m ≠ j) (lm : l ≠ m) :
    Nonempty (Step Z rank i c) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u, g, hu, au, gu, t, bit, even⟩ := r.individual o tree size blank no ml lj
  obtain ⟨v, d, hv, _, dv, w, bit', even'⟩ := r.individual o tree size blank no mm mj
  have base : row G f s.q (c b.tip).val = true := by
    apply o.beta_base r
    intro a ma aj
    by_cases e : a = l
    · exact even' a ma aj (fun diff => lm (e.symm.trans diff))
    exact even a ma aj e
  let z := fun y => if (Z l).inside y then g y else d y
  have left (y) (inL : (Z l).inside y = true) : z y = g y := if_pos inL
  have right (y) (out : (Z l).inside y = false) : z y = d y :=
    if_neg (Bool.eq_false_iff.mp out)
  have join (x y) (xy : G.Adj x y) (hx : (Z l).inside x = true)
      (hy : (Z l).inside y = false) : z x ≠ z y := by
    have bd := (Z l).separate hx hy xy
    rw [s.common _ ml, ← s.common _ mm] at bd
    rw [left _ hx, right _ hy, w.fixed _ ((Z m).disjoint _ bd), ← t.fixed _ hy]
    exact t.proper xy
  have proper : Proper G z := by
    intro x y xy
    cases hx : (Z l).inside x <;> cases hy : (Z l).inside y
    · rw [right _ hx, right _ hy]
      exact w.proper xy
    · exact (join y x (o.sg.symm xy) hy hx).symm
    · exact join x y xy hx hy
    rw [left _ hx, left _ hy]
    exact t.proper xy
  have fixed (y) (out : (Z i).inside y = false) : z y = c y := by
    rw [right _ (outside_child s ml _ out), w.fixed _ (outside_child s mm _ out)]
    exact r.fixed_outer y out
  have free (y) (hy : (Z i).inside y = true) : z y ≠ h := by
    cases a : (Z l).inside y
    · rw [right _ a]; exact w.free y hy
    rw [left _ a]; exact t.free y hy
  have bu : c b.tip ≠ f u := (r.avoid _ ml lj _ hu au).symm
  have diff : f v ≠ f u := by
    rw [gu, dv]
    intro eq
    exact lm (s.unique l ml m mm
      (o.inject (.tail _ (s.seat _ ml)) (.tail _ (s.seat _ mm)) (congrArg Fin.val eq.symm)))
  have odd : OddAt G z (s.drop j) := by
    apply lost_odd o.sg blank au
    · rw [left _ hu, t.chosen]
      exact bu
    intro y ay ne
    cases a : (Z l).inside y with
    | true => rw [left _ a, t.only y ay ne]
    | false =>
      rw [right _ a]
      by_cases e : y = v
      · subst y
        rw [w.chosen]
        exact iff_of_false bu diff
      rw [w.only y ay e]
  have obs := (o.retry proper fixed free odd).resolve_left no
  have tip : z b.tip = c b.tip := by
    rw [right _ (s.separate j o.has l ml lj.symm _ o.geom.tip),
      w.fixed _ (s.separate j o.has m mm mj.symm _ o.geom.tip)]
    exact r.main o.has _ o.geom.tip
  have off := obs.beta_false _ (s.qface o.sg o.has o.full)
  rw [tip] at off
  have combined : row G z s.q (c b.tip).val =
      (row G g s.q (c b.tip).val ^^ row G d s.q (c b.tip).val ^^ row G f s.q (c b.tip).val) := by
    unfold row
    rw [← parity_xor, ← parity_xor]
    congr 1
    funext y
    cases a : (Z l).inside y
    · rw [right _ a, t.fixed _ a]
      simp [Bool.xor_comm]
    rw [left _ a, w.fixed _ (s.separate _ ml _ mm lm _ a)]
    simp
  rw [combined, bit, bit', base] at off
  contradiction

end Reference
end KTreeGraph.GoodBag.Layout
