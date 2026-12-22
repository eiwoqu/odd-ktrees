import ZeroStart
import OneNeighbor
import ZeroExit
import Pivot

namespace KTreeGraph.GoodBag.Locked
open Composition Separator FullBag Blockers KTreeGraph.LocalRepair
variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i : I} {n k : Nat} {c : Coloring n} {h : Fin n}
    {L : GoodBag.Layout Z rank i}
namespace Plan
variable {s : Locked L c h}
variable (P : Plan s)

structure Move (P : Plan s) (u : Nat) (g : Coloring n) : Prop where
  proper : Proper G g
  fixed : ∀ y, strict (Z i) L.q y = false → g y = c y
  avoids : ∀ j ∈ L.L, ∀ y, (Z j).inside y = true → g y ≠ c (P.a j)
  tip : OddAt G g L.q
  now : g u = h
  mark : ∀ v ∈ L.T, (s.w v = c u → ¬ G.Adj v u) → multiplicity G g v (s.w v) % 2 = 1
  retained : ∀ j ∈ L.L, ∀ y, (Z j).inside y = true → G.Adj (P.a j) y → y ≠ u → g y = c y

theorem move (tree : KTree k G) {u} (mu : strict (Z i) L.q u = true)
    (qu : G.Adj L.q u) : ∃ g, Move P u g := by
  obtain ⟨j,mj,ju⟩ := L.cover _ mu
  obtain ⟨S,cut,sub,only,touch⟩ := tree.change_one_at (h:=h) s.bag (P.seat j mj) (Z j)
    (L.common j mj) P.proper_base ju (P.sees _ mj _ ju qu)
    (fun v mv _ => by rw [P.at_bag mv]; exact s.missing v mv)
    (fun y hy ey => by rw [P.same mj hy ey]; exact s.free _ (Plan.sub mj hy))
  let g := swapped P.base S (P.base u) h
  have xu := P.tip_edge qu
  have now : g u = h := by simp [g,swapped,cut.chosen,LocalRepair.trans]
  have off (y) (hy : S y = false) : g y = P.base y := by simp [g,swapped,hy]
  have side (l) (ml : l ∈ L.L) (y) (ly : (Z l).inside y = true) (hy : S y = true) :
      l = j := Classical.byContradiction fun ne =>
    Bool.eq_false_iff.mp (L.separate _ ml _ mj ne _ ly) (sub _ hy)
  refine ⟨g,cut.proper s.sg P.proper_base,?_,?_,?_,now,?_,?_⟩
  · intro y hy
    have o : S y = false := Bool.eq_false_iff.mpr fun t =>
      Bool.eq_false_iff.mp hy (L.inside _ mj y (sub _ t))
    rw [off _ o,P.fixed hy]
  · intro l ml y ly
    cases hy : S y
    · rw [off _ hy]; exact P.missing_on ml ly
    have e := side l ml y ly hy
    subst l
    exact fun e => P.missing_on mj ly ((swapped_away (P.missing_on mj ju).symm
      (s.missing _ (P.seat _ mj)) y).mp e)
  · have loss := loses_one s.sg qu (show g u ≠ c u from
        fun e => s.free _ (Plan.sub mj ju) (e.symm.trans now)) (by
      intro y ey ne
      have o : S y = false := Bool.eq_false_iff.mpr fun e =>
        ne (only _ (P.sees _ mj _ (sub _ e) ey) e)
      rw [off _ o,P.tip_edge ey])
    have even : row G c L.q (c u).val = false := congrFun s.hard.2.2.1 (c u).val
    have no : multiplicity G c L.q (c u) % 2 ≠ 1 :=
      fun e => Bool.noConfusion (((row_at G c L.q (c u)).mpr e).symm.trans even)
    exact ⟨c u,by omega⟩
  · intro v mv avoid
    suffices multiplicity G g v (s.w v) = multiplicity G P.base v (s.w v) by
      rw [this,P.keep_bit mv]
    apply multiplicity_preserved
    intro y vy
    by_cases eq : s.w v = c u
    · have o : S y = false := Bool.eq_false_iff.mpr fun t =>
        avoid eq (touch v (.tail _ mv) y vy t)
      rw [off _ o]
    exact swapped_away (by rw [xu]; exact eq) (s.wh mv) y
  intro l ml y ly ey ne
  have o : S y = false := Bool.eq_false_iff.mpr fun t =>
    ne (only _ (by rw [← side l ml y ly t]; exact ey) t)
  rw [off _ o,P.same ml ly ey]
end Plan
variable (s : Locked L c h)
include s

theorem escape (tree : KTree k G) {j u} (mj : j ∈ L.L) (ju : (Z j).inside u = true)
    (qu : G.Adj L.q u) (cu : c u = s.w (L.drop j)) : Nonempty (Step Z rank i c) := by
  obtain ⟨g,m⟩ := s.allTip.move tree (L.inside _ mj _ ju) qu
  refine s.allTip.finish m.proper m.fixed ?_ m.avoids
  intro v mv
  rcases List.mem_cons.mp mv with rfl | mv
  · exact m.tip
  refine ⟨s.w v,m.mark _ mv ?_⟩
  intro e vu
  have eq := s.inj _ mv _ (L.seat _ mj) (e.trans cu)
  exact L.unseen j mj _ ju (eq ▸ vu)

/-- If the first exit fails, the marked colour of its omitted seat
can be removed on that branch. Restoring the sole endangered mark
requires a second vertex beyond the tip's neighbourhood. -/
theorem pivot (tree : KTree k G) {j v z} (mj : j ∈ L.L) (mv : v ∈ L.T)
    (ev : s.w (L.drop j) = c v)
    (sees : ∀ y, (Z j).inside y = true → G.Adj L.q y → G.Adj v y)
    (zj : (Z j).inside z = true) (vz : G.Adj v z) (nqz : ¬G.Adj L.q z)
    (dz : c z = c L.q) : Nonempty (Step Z rank i c) := by
  classical
  let P := s.alt mj mv ev sees
  have a : P.a j = v := by simp [P,alt]
  obtain ⟨u,mu,qu,cu⟩ := s.locate mv
  obtain ⟨g,m⟩ := P.move tree mu qu
  have distinct (w) (mw : w ∈ L.T) (ne : w ≠ v) : s.w w ≠ c u :=
    fun eq => ne (s.inj _ mw _ mv (eq.trans cu))
  have saved (w) (mw : w ∈ L.T) (ne : w ≠ v) : multiplicity G g w (s.w w) % 2 = 1 :=
    m.mark _ mw (fun eq => (distinct w mw ne eq).elim)
  by_cases ok : OddAt G g v
  · refine P.finish m.proper m.fixed ?_ m.avoids
    intro w mw
    rcases List.mem_cons.mp mw with rfl | mw
    · exact m.tip
    by_cases eq : w = v
    · exact eq.symm ▸ ok
    exact ⟨s.w w,saved _ mw eq⟩
  obtain ⟨e,pr,fixed,fq,loss,within⟩ := Pivot.repair tree (L.common _ mj) s.bag mv
    s.proper m.proper (fun _ mt => m.fixed _ (outsideD mt)) s.missing
    (fun _ ht => s.free _ (Plan.sub mj ht)) zj vz nqz dz qu m.now sees
    (fun _ ht vt ne => m.retained j mj _ ht (by rw [a]; exact vt) ne)
  refine P.finish pr ?_ ?_ ?_
  · intro y hy
    have off : (Z j).inside y = false := Bool.eq_false_iff.mpr fun t =>
      Bool.eq_false_iff.mp hy (L.inside _ mj _ t)
    rw [fixed _ off,m.fixed _ hy]
  · intro w mw
    rcases List.mem_cons.mp mw with rfl | mw
    · obtain ⟨x,hx⟩ := m.tip
      refine ⟨x,?_⟩
      have eq : multiplicity G e L.q x = multiplicity G g L.q x :=
        multiplicity_preserved fun y ey => by rw [fq _ ey]
      exact eq ▸ hx
    by_cases eq : w = v
    · subst w
      have bad : multiplicity G g v (c L.q) % 2 ≠ 1 := fun t => ok ⟨_,t⟩
      exact ⟨c L.q,by omega⟩
    have safe : ¬(s.w w = c L.q ∨ s.w w = c u ∨ s.w w = h) := by
      rintro (r|r|r)
      · exact s.wq mw r
      · exact distinct w mw eq r
      exact s.wh mw r
    have same : multiplicity G e w (s.w w) = multiplicity G g w (s.w w) :=
      multiplicity_preserved fun y _ => within.away safe y
    exact ⟨_,by rw [same]; exact saved _ mw eq⟩
  intro l ml y ly
  by_cases eq : l = j
  · subst l
    have safe : ¬(c (P.a j) = c L.q ∨ c (P.a j) = c u ∨ c (P.a j) = h) := by
      rw [a]
      rintro (r|r|r)
      · exact s.proper (L.geo.joined _ mv) r.symm
      · exact s.der _ mv (r.trans cu).symm
      exact s.hard.2.1 _ mv r
    exact fun e => m.avoids _ ml _ ly ((within.away safe y).mp e)
  rw [fixed _ (L.separate _ ml _ mj eq _ ly)]
  exact m.avoids _ ml _ ly

omit s
open Incidence

theorem close {B F : List Node} {A : Atlas k G B F} {d : Direction} (tree : KTree k G)
    {L : GoodBag.Layout (A.branch tree) (Incidence.rank B F) d}
    {c : Coloring (k+2)} {h : Fin (k+2)}
    (s : Locked L c h) :
    Nonempty (Step (A.branch tree) (Incidence.rank B F) d c) := by
  obtain ⟨y,hy,miss⟩ := s.hard.2.2.2.2
  obtain ⟨j,mj,yj⟩ := L.cover y hy
  obtain ⟨v,mv,ev⟩ := s.mark _ (L.seat j mj)
  by_cases ex : ∃ u, (A.branch tree j).inside u = true ∧ G.Adj u L.q ∧ c u = c v
  · obtain ⟨u,ju,uq,cu⟩ := ex
    exact s.escape tree mj ju (s.sg.symm uq) (cu.trans ev.symm)
  obtain ⟨ret,z,zj,zv,nzq,dz⟩ := A.layout_zero_exit tree L mj mv s.proper s.hard.2.1
    s.free (fun u ju uq e => ex ⟨u,ju,uq,e⟩) ⟨y,yj,miss⟩
  exact s.pivot tree mj mv ev (fun t jt qt => s.sg.symm (ret _ jt (s.sg.symm qt)))
    zj (s.sg.symm zv) (fun e => nzq (s.sg.symm e)) dz

end KTreeGraph.GoodBag.Locked
