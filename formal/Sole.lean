import Trials
import Baseline
import Shadow
import SeparatorSwap

/-!
Section 7, a single auxiliary branch. Recolour all selected neighbours
at once, extending the two-colour class by the birth order. If the
successor is still exceptional, its required extra copy of the tip
colour is already a neighbour outside the prescribed part of the branch.
-/
namespace KTreeGraph.GoodBag.Layout

open Composition Separator Blockers KTreeGraph.LocalRepair
variable {k n u v : Nat} {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i j l : I} {c d f g : Coloring n} {h : Fin n} {b : Full}
    {s : GoodBag.Layout Z rank i}

private theorem star_row (keep : ∀ y, G.Adj v y → d y = c y) :
    row G d v = row G c v := by
  funext x
  unfold row
  congr 1
  funext y
  cases e : G.edge v y
  · simp
  rw [keep y e]

/-- Any subset of the graph can be represented as the part outside
a boundary by taking the complementary vertices as boundary. The
resulting identity is only needed on graph vertices. -/
private theorem swap_effect (sg : Simple G) {S : Nat → Bool} (hu : S u = true)
    (edge : G.Adj v u) (ne : c u ≠ h)
    (only : ∀ y, G.Adj v y → S y = true → y = u) :
    ∃ e : Nat → Bool, e v = true ∧ ∀ t,
      row G (swapped c S (c u) h) t = change (row G c t) h.val (c u).val (e t) := by
  let W : Zone G := {
    boundary := G.verts.filter fun y => !S y
    inside := fun _ => false
    separate := by simp
    disjoint := fun _ _ => rfl
    full := none }
  have onV (y) (my : y ∈ G.verts) : SeparatorSwap.parent W y = S y := by
    simp [SeparatorSwap.parent,W,my]
  let e := fun t => region G c (SeparatorSwap.parent W) t (c u).val ^^
    region G c (SeparatorSwap.parent W) t h.val
  refine ⟨e,?_,?_⟩
  · have pu := (onV _ (sg.ends edge).2.1).trans hu
    have flip := SeparatorSwap.single_flip (c := c) (x := c u) sg W ne edge pu
      (fun y vy hy => only y vy ((onV _ (sg.ends vy).2.1).symm.trans hy)) (.inl rfl)
    rw [SeparatorSwap.temporary_row] at flip
    change change (row G c v) h.val (c u).val (e v) h.val = _ at flip
    cases bit : e v
    · rw [bit] at flip
      cases q : row G c v h.val <;> simp [change,q] at flip
    · rfl
  · intro t
    refine Eq.trans (star_row ?_) (SeparatorSwap.temporary_row W c (c u) h t)
    intro y ty
    simp only [SeparatorSwap.temporary,swapped,onV y (sg.ends ty).2.1]

namespace Reference
variable (r : Reference s c h j b f) (o : s.Obstacle c h j b)
include r o

/-- The selected colours d and β can be exchanged as a class beyond the
neighbours of a. In particular no h is introduced and no neighbour of a
in the auxiliary branch retains d. -/
private theorem together (tree : KTree k G) (ml : l ∈ s.L) (ne : l ≠ j)
    (blank : row G f (s.drop j) = zero)
    (odd : region G f (Z l).inside (s.drop j) (c s.q).val = true) :
    ∃ g : Coloring n, Proper G g ∧ (∀ y, (Z l).inside y = false → g y = f y) ∧
      (∀ y, (Z i).inside y = true → g y ≠ h) ∧ OddAt G g (s.drop j) ∧
      (∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → g y ≠ c s.q) ∧
      (∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → G.Adj s.q y → g y ≠ c b.tip) := by
  let a := s.drop j
  let W := fun x => x = c s.q ∨ x = c b.tip
  let d := replace f (Z l).inside (c s.q).val (c b.tip)
  have ma : a ∈ s.q :: s.T := .tail _ (s.seat _ o.has)
  have ab := o.bag_ne s.q (.head _)
  have bh := o.all_free o.has _ o.geom.tip
  have qh := o.free _ s.geo.tip
  have move : Shadow.Within W f d := by
    intro y
    unfold d replace
    split
    · rename_i m
      exact .inr ⟨.inl (Fin.ext m.2),.inr rfl⟩
    exact .inl rfl
  have fringe (x y : Nat) (ix : (Z l).inside x = true) (oy : (Z l).inside y = false)
      (xy : G.Adj x y) : y ∈ s.q :: s.T := (s.common l ml) ▸ (Z l).separate ix oy xy
  have bd : ∀ ⦃x y⦄, Shadow.loose G (Z l).inside a x → (Z l).inside y = false →
      G.Adj x y → Shadow.star G a y := by
    intro x y hx hy e
    by_cases eq : y = a
    · exact .inl eq
    exact .inr (o.front_clique.pair ma (fringe x y hx.1 hy e) (Ne.symm eq))
  have avoids (x y : Nat) (ix : (Z l).inside x = true)
      (ny : ¬Shadow.loose G (Z l).inside a y) (xy : G.Adj x y) : f y ≠ c b.tip := by
    cases hy : (Z l).inside y
    · have m := fringe x y ix hy xy
      rw [r.front _ m]
      exact o.bag_ne _ m
    have star : Shadow.star G a y := Classical.byContradiction fun no => ny ⟨hy,no⟩
    have ya : y ≠ a := fun eq => Bool.eq_false_iff.mp
      ((Z l).disjoint y (by rw [s.common _ ml,eq]; exact ma)) hy
    exact r.avoid _ ml ne y hy (star.resolve_left ya)
  have part : ∀ ⦃x y⦄, ¬Shadow.loose G (Z l).inside a x →
      ¬Shadow.loose G (Z l).inside a y → G.Adj x y → d x ≠ d y := by
    intro x y nx ny xy
    unfold d replace
    split <;> rename_i hx
    · split <;> rename_i hy
      · exact (r.proper xy (Fin.ext (hx.2.trans hy.2.symm))).elim
      · exact (avoids x y hx.1 ny xy).symm
    · split <;> rename_i hy
      · exact avoids y x hy.1 nx (o.sg.symm xy)
      exact r.proper xy
  obtain ⟨g,pr,keep,changed⟩ := Shadow.extend tree (o.front_clique.subset ma) bd r.proper part move
  have star (y) (ay : G.Adj (s.drop j) y) : g y = d y := keep _ (fun w => w.2 (.inr ay))
  refine ⟨g,pr,fun y off => (keep _ (fun w => Bool.eq_false_iff.mp off w.1)).trans
    (outside off),?_,?_,?_,?_⟩
  · intro y iy eq
    exact r.free y iy ((changed.away (fun m => m.elim qh.symm bh.symm) y).mp eq)
  · apply odd_iff.mpr
    rw [star_row star]
    unfold d
    rw [replacement_row,blank,odd]
    apply witnessed (x := (c s.q).val)
    have diff : (c s.q).val ≠ (c b.tip).val := fun eq => ab (Fin.ext eq)
    simp [change,zero,pair,diff]
  · intro y iy ay eq
    rw [star y ay] at eq
    exact omitted iy (fun e => ab (Fin.ext e.symm)) (congrArg Fin.val eq)
  intro y iy ay qy
  have diff : f y ≠ c s.q := by rw [← r.front s.q (.head _)]; exact (r.proper qy).symm
  rw [star y ay]
  simpa [d,replace,Fin.val_inj,diff] using r.avoid l ml ne y iy ay

end Reference

namespace Obstacle
variable (o : s.Obstacle c h j b)
include o

/-- A wholesale replacement of the remaining copies of the old tip
colour is proper once none of them sees the original a. -/
private theorem remove_q (ml : l ∈ s.L)
    (avoid : ∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → c y ≠ c s.q) :
    Proper G (replace c (Z l).inside (c s.q).val h) := by
  have clear (x y : Nat) (ix : (Z l).inside x = true) (col : (c x).val = (c s.q).val)
      (edge : G.Adj x y) : c y ≠ h := by
    cases iy : (Z l).inside y
    · have mem := (Z l).separate ix iy edge
      rw [s.common _ ml] at mem
      intro cy
      have ya := o.inject mem (.tail _ (s.seat _ o.has))
        (congrArg Fin.val (cy.trans o.omitted.symm))
      exact avoid _ ix (ya ▸ o.sg.symm edge) (Fin.ext col)
    exact o.all_free ml _ iy
  intro x y edge
  unfold replace
  split <;> rename_i hx
  · split <;> rename_i hy
    · exact (o.pr edge (Fin.ext (hx.2.trans hy.2.symm))).elim
    · exact (clear x y hx.1 hx.2 edge).symm
  · split <;> rename_i hy
    · exact clear y x hy.1 hy.2 (o.sg.symm edge)
    exact o.pr edge

private theorem stable_q (ml : l ∈ s.L) (miss : ∀ y, (Z l).inside y = true → d y ≠ c s.q)
    (eq : d s.q = c s.q) : stable (Z l) d := by
  refine ⟨c s.q,miss,?_⟩
  intro b' hb'
  exact ⟨s.q,s.qface o.sg ml hb',by rw [s.common _ ml]; exact .head _,eq⟩

/-- The final transposition in the zero-contribution case can start at
any auxiliary neighbour of q outside A: the one-neighbour lemma itself
separates all the later neighbours of q. -/
private theorem finish_sole (tree : KTree k G) (ml : l ∈ s.L) (ne : l ≠ j)
    (avoid : ∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → c y ≠ c s.q)
    (iu : (Z l).inside u = true) (qu : G.Adj s.q u) (off : ¬G.Adj (s.drop j) u) :
    Nonempty (Step Z rank i c) := by
  let d := replace c (Z l).inside (c s.q).val h
  have pd : Proper G d := o.remove_q ml avoid
  have qh := o.free s.q s.geo.tip
  have miss (y) (iy : (Z l).inside y = true) : d y ≠ c s.q := by
    intro eq
    exact Separator.omitted (h := h) iy (fun he => qh (Fin.ext he.symm)) (congrArg Fin.val eq)
  have bd (y) (my : y ∈ s.q :: s.T) : (Z l).inside y = false :=
    (Z l).disjoint y (by rw [s.common _ ml]; exact my)
  have fixed (y) (oy : (Z l).inside y = false) : d y = c y := outside oy
  have anchor : row G d (s.drop j) = row G c (s.drop j) := by
    apply star_row
    intro y ay
    cases iy : (Z l).inside y
    · exact fixed _ iy
    simp [d,replace,Fin.val_inj,avoid _ iy ay]
  by_cases hit : ∃ v ∈ b.face, region G c (Z l).inside v (c s.q).val = true
  · exact o.changeII ml ne pd fixed (o.stable_q ml miss (fixed _ (bd _ (.head _)))) anchor
      (x := (c s.q).val) (fun eq => qh (Fin.ext eq)) _ hit
      (fun v _ => replacement_row G c _ _ _ v)
  have unchanged (v) (mv : v ∈ b.face) : row G d v = row G c v := by
    have no := Bool.eq_false_iff.mpr (fun a => hit ⟨v,mv,a⟩)
    unfold d
    rw [replacement_row,no]
    rfl
  have clear (y) (iy : (Z l).inside y = true) (qy : G.Adj s.q y) : d y ≠ h := by
    simpa [d,replace,Fin.val_inj,Ne.symm (o.pr qy)] using o.all_free ml y iy
  have absent (y) (my : y ∈ s.q :: s.T) (yu : G.Adj y u) : d y ≠ h := by
    rw [fixed _ (bd _ my)]
    exact o.properties.1 _ ((o.face _).mpr ⟨my,fun eq => off (eq ▸ yu)⟩)
  obtain ⟨S,cut,sub,one,touch⟩ := tree.change_one_at o.front_clique
    (List.mem_cons_self (a := s.q) (l := s.T)) (Z l) (s.common _ ml) pd iu qu absent clear
  let e := swapped d S (d u) h
  have fix (y) (oy : (Z l).inside y = false) : e y = c y := by
    have sy : S y = false := Bool.eq_false_iff.mpr (fun he => Bool.eq_false_iff.mp oy (sub y he))
    simp [e,swapped,sy,fixed y oy]
  have missed (y) (iy : (Z l).inside y = true) : e y ≠ c s.q :=
    fun eq => miss _ iy ((swapped_away (Ne.symm (miss _ iu)) qh _).mp eq)
  have pres : row G e (s.drop j) = row G c (s.drop j) := by
    refine (star_row ?_).trans anchor
    intro y ay
    have sy := Bool.eq_false_iff.mpr (fun hs =>
      off (touch _ (.tail _ (s.seat _ o.has)) y ay hs))
    simp [e,swapped,sy]
  obtain ⟨bits,toggle,rows⟩ := swap_effect o.sg cut.chosen qu (clear u iu qu) one
  refine o.changeII ml ne (cut.proper o.sg pd) fix
    (o.stable_q ml missed (fix _ (bd _ (.head _)))) pres (x := (d u).val)
    (fun eq => clear _ iu qu (Fin.ext eq)) bits ⟨s.q,s.qface o.sg o.has o.full,toggle⟩ ?_
  intro y my
  rw [rows,unchanged y my]

end Obstacle

namespace Reference

/-- A still-exceptional successor forces a β-coloured neighbour of q in
the auxiliary branch. It cannot belong to A after the simultaneous
replacement. Thus no comparison of two separate trials is required. -/
private theorem extra (o : s.Obstacle g h j b) (tree : KTree k G)
    (ml : l ∈ s.L) (ne : l ≠ j) (only : ∀ t ∈ s.L, t ≠ j → t = l)
    (avoid : ∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → g y ≠ g s.q)
    (none : ∀ y, (Z l).inside y = true → G.Adj (s.drop j) y → G.Adj s.q y → g y ≠ g b.tip) :
    Nonempty (Step Z rank i g) := by
  obtain ⟨b',eq,t,mt,nj,u,iu,qu,color⟩ :=
    s.second o.sg o.pr o.front o.free o.has o.omitted o.bad
  have eb := Option.some.inj (eq.symm.trans o.full)
  subst b'
  have et := only t mt nj
  subst t
  exact o.finish_sole tree ml ne avoid iu qu (fun ay => none u iu ay qu color)

/-- The single-auxiliary-branch exit. The odd regional parity is the
one obtained by comparing the two parent-side coordinates at a. -/
theorem sole (r : Reference s c h j b f) (o : s.Obstacle c h j b)
    (tree : KTree k G) (ml : l ∈ s.L) (ne : l ≠ j) (only : ∀ t ∈ s.L, t ≠ j → t = l)
    (blank : row G f (s.drop j) = zero)
    (odd : region G f (Z l).inside (s.drop j) (c s.q).val = true) :
    Nonempty (Step Z rank i c) := by
  obtain ⟨g,pr,fix,free,good,avoid,none⟩ := r.together o tree ml ne blank odd
  have outsideAll (v) (ext : (Z i).inside v = false) (t) (mt : t ∈ s.L) :
      (Z t).inside v = false := Bool.eq_false_iff.mpr fun inside =>
    Bool.eq_false_iff.mp ext ((Bool.and_eq_true ..).mp (s.inside t mt v inside)).1
  have fixed (v) (ext : (Z i).inside v = false) : g v = c v :=
    (fix v (outsideAll _ ext l ml)).trans (r.fixed v (fun t mt _ => outsideAll _ ext t mt))
  have tip : g s.q = c s.q := (fix _ ((Z l).disjoint _
    (by rw [s.common _ ml]; exact .head _))).trans (r.front _ (.head _))
  have keep (v) (iv : (Z j).inside v = true) : g v = c v :=
    (fix _ (s.separate _ o.has _ ml ne.symm _ iv)).trans (r.main o.has _ iv)
  rcases o.trial pr fixed tip keep free good with st | obs
  · exact st
  apply Step.back fixed
  apply extra obs tree ml ne only
  · rw [tip]; exact avoid
  rw [keep b.tip o.geom.tip]
  exact none

end Reference
end KTreeGraph.GoodBag.Layout
