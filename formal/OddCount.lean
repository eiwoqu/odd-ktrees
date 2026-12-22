import FindHit
import Baseline
import SeparatorSwap

/-!
The parity comparison for a sole auxiliary branch. Swapping d and β
inside the current zone is the parent-side exchange of Section 7
followed by the global exchange. The original exterior is fixed from
the start and the new exceptional branch uses the new name of β.
-/
namespace KTreeGraph.GoodBag.Layout.Reference
open Composition Separator SeparatorSwap Blockers KTreeGraph.LocalRepair

variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i j l : I} {n : Nat} {c f : Coloring n} {h : Fin n} {b : Full}
    {s : GoodBag.Layout Z rank i}

private def opposite (s : GoodBag.Layout Z rank i) (sg : Simple G) : Zone G where
  boundary := s.T
  inside := fun v => !(Z i).inside v && decide (v ∉ s.T)
  disjoint := by intro v m; simp [m]
  separate := by
    intro v w mv mw e
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at mv
    by_cases m : w ∈ s.T
    · exact m
    cases inside : (Z i).inside w with
    | false => simp [inside,m] at mw
    | true => exact (mv.2 (s.geo.attach inside mv.1 (sg.symm e))).elim
  full := none

private theorem parent_opposite (s : GoodBag.Layout Z rank i) (sg : Simple G) :
    parent (opposite s sg) = (Z i).inside := by
  funext v
  by_cases m : v ∈ s.T
  · simp [parent,opposite,m,(Z i).disjoint _ (s.geo.boundary m)]
  simp [parent,opposite,m]

variable (r : Reference s c h j b f) (o : s.Obstacle c h j b)
include r o

/-- The only interior contributions to the d-coordinate at a are the
tip itself and the new neighbours of a in the auxiliary branch. -/
private theorem split (ml : l ∈ s.L) (ne : l ≠ j)
    (only : ∀ t ∈ s.L, t ≠ j → t = l) :
    region G f (Z i).inside (s.drop j) (c s.q).val =
      (true ^^ region G f (Z l).inside (s.drop j) (c s.q).val) ∧
    region G f (Z i).inside (s.drop j) (c b.tip).val = false := by
  have adj := o.sg.symm (s.geo.joined _ (s.seat _ o.has))
  have fq := r.front _ (List.mem_cons_self ..)
  have other (v : Nat) (mv : (Z i).inside v = true) (av : G.Adj (s.drop j) v)
      (vq : v ≠ s.q) : (Z l).inside v = true := by
    obtain ⟨t,mt,m⟩ := s.cover v (by simp [FullBag.strict,mv,vq])
    have diff : t ≠ j := fun eq => s.unseen _ o.has _ (eq ▸ m) av
    exact (only _ mt diff) ▸ m
  constructor
  · have single : parity G.verts (fun v => v == s.q) = true := by
      unfold parity
      rw [← List.count_eq_countP,o.sg.nodup.count,if_pos (o.sg.ends adj).2.1]
      rfl
    rw [← single]
    unfold region
    rw [← parity_xor]
    congr 1
    funext v
    by_cases vq : v = s.q
    · subst v
      have out := (Z l).disjoint s.q (by rw [s.common _ ml]; exact .head _)
      change G.edge (s.drop j) s.q = true at adj
      simp [out,adj,fq,s.geo.tip]
    have iff : ((Z i).inside v = true ∧ G.edge (s.drop j) v = true) ↔
        ((Z l).inside v = true ∧ G.edge (s.drop j) v = true) :=
      ⟨fun g => ⟨other v g.1 g.2 vq,g.2⟩,
       fun g => ⟨((Bool.and_eq_true ..).mp (s.inside _ ml _ g.1)).1,g.2⟩⟩
    apply Bool.eq_iff_iff.mpr
    have off : (v == s.q) = false := by simp [vq]
    simp [off,iff]
  apply parity_of_false
  intro v _ hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at hv
  by_cases vq : v = s.q
  · subst v
    exact o.bag_ne _ (.head _) (fq.symm.trans hv.2)
  exact r.avoid _ ml ne _ (other _ hv.1.1 hv.1.2 vq) hv.1.2 hv.2

/-- If m is even we can switch the names of d and β inside the zone.
This restores a nonzero row at a while leaving all auxiliary neighbours
of a free of the switched tip colour. -/
theorem switch (ml : l ∈ s.L) (ne : l ≠ j)
    (only : ∀ t ∈ s.L, t ≠ j → t = l)
    (blank : row G f (s.drop j) = zero)
    (even : region G f (Z l).inside (s.drop j) (c s.q).val = false) :
    Nonempty (Step Z rank i c) ∨
    ∃ d : Coloring n, s.Obstacle d h j b ∧
      (∀ v, (Z i).inside v = false → d v = c v) ∧
      ∀ t ∈ s.L, t ≠ j → ∀ v, (Z t).inside v = true →
        G.Adj (s.drop j) v → d v ≠ d b.tip := by
  let W := opposite s o.sg
  let d := temporary W f (c s.q) (c b.tip)
  have mask : parent W = (Z i).inside := parent_opposite s o.sg
  have pr : Proper G d := by
    refine temporary_proper o.sg r.proper ?_
    intro v mv
    change v ∈ s.T at mv
    rw [r.front _ (.tail _ mv)]
    exact ⟨(o.pr (s.geo.joined _ mv)).symm,o.bag_ne _ (.tail _ mv)⟩
  have out (v : Nat) (mv : (Z i).inside v = false) : d v = c v := by
    have eq : f v = c v := r.fixed v fun t mt _ =>
      Bool.eq_false_iff.mpr fun yes =>
        Bool.eq_false_iff.mp mv ((Bool.and_eq_true ..).mp (s.inside _ mt _ yes)).1
    simp [d,temporary,swapped,mask,mv,eq]
  have perm (v : Nat) (mv : (Z i).inside v = true) :
      d v = LocalRepair.trans (c s.q) (c b.tip) (f v) := by
    simp [d,temporary,swapped,mask,mv]
  have free (v : Nat) (mv : (Z i).inside v = true) : d v ≠ h := by
    intro eq
    exact r.free v mv ((swapped_away (o.free _ s.geo.tip).symm
      (o.all_free o.has _ o.geom.tip).symm _).mp eq)
  have odd : OddAt G d (s.drop j) := by
    obtain ⟨count,no⟩ := r.split o ml ne only
    have diff : region G f (parent W) (s.drop j) (c s.q).val ≠
        region G f (parent W) (s.drop j) (c b.tip).val := by
      rw [mask,count,no,even]
      decide
    apply odd_iff.mpr
    apply witnessed (x := (c b.tip).val)
    unfold d
    rw [flip W f (o.bag_ne _ (.head _)) diff,blank]
    rfl
  rcases o.retry pr out free odd with done | bad
  · exact .inl done
  refine .inr ⟨d,bad,out,?_⟩
  intro t mt tj v hv av eq
  rw [perm _ ((Bool.and_eq_true ..).mp (s.inside _ mt _ hv)).1,
    perm _ ((Bool.and_eq_true ..).mp (s.inside _ o.has _ o.geom.tip)).1,
    r.main o.has _ o.geom.tip] at eq
  exact r.avoid _ mt tj v hv av (trans_injective _ _ eq)


/-- Either the inner exchange gives a complete local refinement, or
the actual number m in the sole auxiliary branch is odd. -/
theorem odd_or_step (size : 3 ≤ b.face.length) (ml : l ∈ s.L) (ne : l ≠ j)
    (only : ∀ t ∈ s.L, t ≠ j → t = l) (blank : row G f (s.drop j) = zero) :
    Nonempty (Step Z rank i c) ∨ region G f (Z l).inside (s.drop j) (c s.q).val = true := by
  cases ev : region G f (Z l).inside (s.drop j) (c s.q).val with
  | true => exact .inr rfl
  | false =>
    left
    rcases r.switch o ml ne only blank ev with done | ⟨_,bad,fix,avoid⟩
    · exact done
    exact Step.back fix (bad.resolve size avoid)

end KTreeGraph.GoodBag.Layout.Reference
