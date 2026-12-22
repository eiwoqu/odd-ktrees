import Fork
import Local

namespace KTreeGraph.GoodBag
open Composition Separator FullBag Blockers KTreeGraph.LocalRepair
variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i : I} {n : Nat} {c d : Coloring n} {h : Fin n}
    {L : Layout Z rank i}

structure Locked (L : Layout Z rank i) (c : Coloring n) (h : Fin n) where
  sg : Simple G
  proper : Proper G c
  good : goodOn G c (Z i).boundary
  free : ∀ u, (Z i).inside u = true → c u ≠ h
  hard : L.HardZero c h
  w : Coloring n
  mark : ∀ v ∈ L.T, ∃ y ∈ L.T, w v = c y
  inj : ∀ v ∈ L.T, ∀ y ∈ L.T, w v = w y → v = y
  der : ∀ v ∈ L.T, w v ≠ c v
  rowEq : ∀ v ∈ L.T, row G c v = pair h.val (w v).val

theorem lock (sg : Simple G) (pr : Proper G c) (good : goodOn G c (Z i).boundary)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    (hard : L.HardZero c h) : Nonempty (Locked L c h) := by
  obtain ⟨π,_,mt,r⟩ := hard.2.2.2.1.2
  let w : Coloring n := fun v => if b : π v < n then ⟨π v,b⟩ else h
  have same (v) (hv : v ∈ L.T) : (w v).val = π v := by
    obtain ⟨y,_,e⟩ := List.mem_map.mp (mt.image _ hv)
    have b : π v < n := e ▸ (c y).isLt
    simp [w,b]
  refine ⟨⟨sg,pr,good,free,hard,w,?_,?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨y,hy,e⟩ := List.mem_map.mp (mt.image _ hv)
    exact ⟨y,hy,Fin.ext ((same v hv).trans e.symm)⟩
  · intro v hv y hy e
    exact mt.injective hv hy (by rw [← same _ hv,← same _ hy,e])
  · intro v hv eq
    exact (r v hv).1 (by rw [← same _ hv,eq])
  intro v hv
  rw [same _ hv,(r v hv).2.1]

namespace Locked
variable (s : Locked L c h)
include s
theorem missing (v) (hv : v ∈ L.q :: L.T) : c v ≠ h := by
  rcases List.mem_cons.mp hv with rfl | m
  · exact s.free _ L.geo.tip
  exact s.hard.2.1 _ m

theorem bag : Clique G (L.q :: L.T) := by
  have qv : L.q ∈ G.verts := by
    obtain ⟨j,hj,_⟩ := s.hard.1
    exact (s.sg.ends (L.geo.joined _ (L.seat _ hj))).1
  refine ⟨List.nodup_cons.mpr ⟨L.qnot s.sg,L.geo.face.nodup⟩,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | m
    · exact qv
    exact L.geo.face.subset m
  intro v y hv hy ne
  rcases List.mem_cons.mp hv with rfl | hv <;> rcases List.mem_cons.mp hy with rfl | hy
  · contradiction
  · exact L.geo.joined _ hy
  · exact s.sg.symm (L.geo.joined _ hv)
  exact L.geo.face.pair hv hy ne

theorem wh {v} (m : v ∈ L.T) : s.w v ≠ h := by
  obtain ⟨y,my,e⟩ := s.mark _ m
  rw [e]
  exact s.hard.2.1 _ my

theorem wq {v} (m : v ∈ L.T) : s.w v ≠ c L.q := by
  obtain ⟨y,my,e⟩ := s.mark _ m
  rw [e]
  exact (s.proper (L.geo.joined _ my)).symm

theorem bit {v} (m : v ∈ L.T) : multiplicity G c v (s.w v) % 2 = 1 := by
  rw [← row_at,s.rowEq _ m]
  exact pair_last fun e => s.wh m (Fin.ext e)

theorem locate {v} (m : v ∈ L.T) :
    ∃ u, strict (Z i) L.q u = true ∧ G.Adj L.q u ∧ c u = s.w v := by
  obtain ⟨y,my,e⟩ := s.mark _ m
  have cnt := odd_inside s.sg L.geo.face s.proper (L.geo.old s.sg) s.hard.2.2.1 my
  apply Classical.byContradiction
  intro no
  have none : region G c (strict (Z i) L.q) L.q (c y).val = false := by
    apply parity_of_false
    intro u _ a
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at a
    exact no ⟨u,a.1.1,a.1.2,a.2.trans e.symm⟩
  simp [cnt] at none

omit s in
theorem outsideD {u} (m : u ∈ L.q :: L.T) : strict (Z i) L.q u = false := by
  rcases List.mem_cons.mp m with rfl | a
  · simp [strict]
  simp [strict,(Z i).disjoint _ (L.geo.boundary a)]

/-- Each child is assigned a seat whose colour will be omitted.
It must be retained at the attachment, and its old marks must be safe. -/
structure Plan (s : Locked L c h) where
  a : I → Nat
  seat : ∀ j ∈ L.L, a j ∈ L.q :: L.T
  keep : ∀ j ∈ L.L, a j ≠ L.drop j
  safe : ∀ j ∈ L.L, ∀ y ∈ L.T, s.w y = c (a j) → y = L.drop j
  sees : ∀ j ∈ L.L, ∀ y, (Z j).inside y = true → G.Adj L.q y → G.Adj (a j) y

def allTip : Plan s where
  a := fun _ => L.q
  seat := fun _ _ => .head _
  keep := fun j m e => L.qnot s.sg (e.symm ▸ L.seat j m)
  safe := fun _ _ _ m e => (s.wq m e).elim
  sees := fun _ _ _ _ e => e

noncomputable def alt {j v} (mj : j ∈ L.L) (mv : v ∈ L.T)
    (e : s.w (L.drop j) = c v)
    (sees : ∀ y, (Z j).inside y = true → G.Adj L.q y → G.Adj v y) : Plan s := by
  classical
  refine ⟨fun l => if l = j then v else L.q,?_,?_,?_,?_⟩
  · intro l _
    split
    · exact .tail _ mv
    exact .head _
  · intro l m
    split
    · next eq => subst l; exact fun d => s.der _ (L.seat _ mj) (by rw [e,d])
    exact s.allTip.keep _ m
  · intro l m y my
    split
    · next eq => subst l; exact fun d => s.inj _ my _ (L.seat _ mj) (d.trans e.symm)
    exact s.allTip.safe _ m y my
  intro l _
  split
  · next eq => subst l; exact sees
  exact fun _ _ a => a


omit s
namespace Plan
variable {s : Locked L c h} (P : Plan s)
def per (j : I) : Coloring n := replace c (Z j).inside (c (P.a j)).val h

noncomputable def base : Coloring n := by
  classical
  exact fun y => if e : covers Z L.L y then P.per e.choose y else c y

theorem sub {j y} (m : j ∈ L.L) (t : (Z j).inside y = true) : (Z i).inside y = true :=
  ((Bool.and_eq_true ..).mp (L.inside j m y t)).1

theorem fixed {y} (o : strict (Z i) L.q y = false) : P.base y = c y := by
  have no : ¬covers Z L.L y := fun ⟨j,m,t⟩ => Bool.eq_false_iff.mp o (L.inside j m y t)
  simp [base,no]

theorem at_child {j y} (m : j ∈ L.L) (t : (Z j).inside y = true) :
    P.base y = P.per j y := by
  have ex : covers Z L.L y := ⟨j,m,t⟩
  have e : ex.choose = j := Classical.byContradiction fun ne =>
    Bool.eq_false_iff.mp (L.separate _ ex.choose_spec.1 j m ne _ ex.choose_spec.2) t
  simp [base,ex,e]

theorem at_bag {y} (m : y ∈ L.q :: L.T) : P.base y = c y :=
  P.fixed (outsideD m)

theorem missing_on {j y} (m : j ∈ L.L) (t : (Z j).inside y = true) :
    P.base y ≠ c (P.a j) := by
  rw [P.at_child m t]
  exact fun e => omitted t (fun h' => s.missing _ (P.seat j m) (Fin.ext (Eq.symm h')))
    (congrArg Fin.val e)

theorem same {j y} (m : j ∈ L.L) (t : (Z j).inside y = true) (e : G.Adj (P.a j) y) :
    P.base y = c y := by
  rw [P.at_child m t]
  simp [per,replace,Fin.val_inj,(s.proper e).symm]

theorem proper_base : Proper G P.base := by
  have localGood (u v) (m : strict (Z i) L.q u = true) (e : G.Adj u v) :
      P.base u ≠ P.base v := by
    obtain ⟨j,mj,t⟩ := L.cover _ m
    have clear : Clear G c (Z j).inside h := by
      intro y z hy yz
      exact L.geo.clear s.hard.2.1 s.free (L.inside j mj _ hy) yz
    have av : P.base v = P.per j v := by
      cases hv : (Z j).inside v
      · have bd := (Z j).separate t hv e
        rw [L.common _ mj] at bd
        exact (P.at_bag bd).trans (outside hv).symm
      exact P.at_child mj hv
    rw [P.at_child mj t,av]
    exact (proper_replace s.sg s.proper clear _) e
  intro u v e
  cases mu : strict (Z i) L.q u
  · cases mv : strict (Z i) L.q v
    · rw [P.fixed mu,P.fixed mv]
      exact s.proper e
    exact (localGood v u mv (s.sg.symm e)).symm
  exact localGood _ _ mu e

theorem keep_bit {v} (mv : v ∈ L.T) : multiplicity G P.base v (s.w v) % 2 = 1 := by
  suffices multiplicity G P.base v (s.w v) = multiplicity G c v (s.w v) by
    rw [this,s.bit mv]
  apply multiplicity_preserved
  intro y vy
  cases my : strict (Z i) L.q y
  · rw [P.fixed my]
  obtain ⟨j,mj,t⟩ := L.cover _ my
  have diff : s.w v ≠ c (P.a j) := fun e =>
    L.unseen j mj y t (P.safe j mj v mv e ▸ vy)
  rw [P.at_child mj t]
  simp only [per, replace]
  split
  · next hyp => simp [(s.wh mv).symm,Fin.ext hyp.2,diff.symm]
  exact Iff.rfl

theorem tip_edge {y} (a : G.Adj L.q y) : P.base y = c y := by
  cases hy : strict (Z i) L.q y
  · exact P.fixed hy
  obtain ⟨j,mj,t⟩ := L.cover _ hy
  exact P.same mj t (P.sees _ mj _ t a)

theorem finish (pd : Proper G d)
    (fixed : ∀ y, strict (Z i) L.q y = false → d y = c y)
    (ok : goodOn G d (L.q :: L.T))
    (absent : ∀ j ∈ L.L, ∀ u, (Z j).inside u = true → d u ≠ c (P.a j)) :
    Nonempty (Step Z rank i c) := by
  have st (j : I) (m : j ∈ L.L) : stable (Z j) d := by
    refine ⟨_,absent j m,?_⟩
    intro b hb
    have hv := P.seat j m
    exact ⟨_, ((L.shape j m b hb).2 _).mpr ⟨hv,P.keep _ m⟩,
      by rw [L.common _ m]; exact hv, fixed _ (outsideD hv)⟩
  apply L.close s.sg s.good pd (fun _ o => fixed _ (by simp [strict,o])) ok
    (K := L.L) (fun _ => Iff.rfl)
    (L.nd.imp_of_mem fun mj ml ne => L.separate _ mj _ ml ne)
  generalize L.L = K at st ⊢
  cases K with
  | nil => trivial
  | cons j K => exact ⟨(st j (.head _)).now,fun l ml => st l (.tail _ ml)⟩

end Plan
end Locked
end KTreeGraph.GoodBag
