import Changes

namespace KTreeGraph
open Blockers Composition FullBag Separator Auxiliary

variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i j l : I} {n : Nat} {c d : Coloring n} {h : Fin n} {b : Full}
    {s : GoodBag.Layout Z rank i}

/-- Changing the input inside its zone does not change the requirement
on the final trial at any exterior vertex. -/
theorem Composition.Step.back (fixed : ∀ v, (Z i).inside v = false → d v = c v)
    (st : Nonempty (Step Z rank i d)) : Nonempty (Step Z rank i c) := by
  obtain ⟨t⟩ := st
  exact ⟨⟨t.trial,t.M,t.L,t.proper,fun v m => (t.fixed v m).trans (fixed v m),
    t.common,t.apart,t.interior,t.smaller,t.front,t.complete,t.order⟩⟩

namespace GoodBag.Layout.Obstacle
variable (o : s.Obstacle c h j b)
include o

theorem beta_false (v : Nat) (hv : v ∈ b.face) :
    row G c v (c b.tip).val = false := by
  obtain ⟨_,_,p⟩ := o.state.pattern
  have m : (c v).val ∈ o.state.T := List.mem_map.mpr ⟨v,hv,rfl⟩
  have zero := p.no_β m
  change row G c (lookup s c b (c v).val) (c b.tip).val = false at zero
  rw [o.back ((o.face _).mp hv).1] at zero
  exact zero

theorem h_true (v : Nat) (hv : v ∈ b.face) : row G c v h.val = true := by
  obtain ⟨π,_,p⟩ := o.state.pattern
  have m : (c v).val ∈ o.state.T := List.mem_map.mpr ⟨v,hv,rfl⟩
  have eq := p.row _ m
  change row G c (lookup s c b (c v).val) = pair h.val (π (c v).val) at eq
  rw [o.back ((o.face _).mp hv).1] at eq
  rw [eq]
  exact pair_first (o.state.ne_h (p.m.image _ m)).symm

theorem retry (pr : Proper G d)
    (fixed : ∀ v, (Z i).inside v = false → d v = c v)
    (free : ∀ v, (Z i).inside v = true → d v ≠ h)
    (odd : OddAt G d (s.drop j)) :
    Nonempty (Step Z rank i c) ∨ s.Obstacle d h j b := by
  have same (v : Nat) : row G d v h.val = row G c v h.val := by
    unfold row
    congr 1
    funext u
    cases inside : (Z i).inside u with
    | false => rw [fixed u inside]
    | true => simp [Fin.val_inj,free u inside,o.free u inside]
  have good : goodOn G d (Z i).boundary := by
    intro v hv
    by_cases m : v ∈ s.T
    · by_cases eq : v = s.drop j
      · exact eq.symm ▸ odd
      exact odd_iff.mpr (witnessed ((same v).trans
        (o.h_true _ ((o.face _).mpr ⟨.tail _ m,eq⟩))))
    exact transport (R := fun y => (Z i).inside y = true) o.sg
      (fun _ _ hin out edge => s.geo.attach hin (Bool.eq_false_iff.mpr out) edge)
      (fun y out => fixed y (Bool.eq_false_iff.mpr out))
      (Bool.eq_false_iff.mp ((Z i).disjoint v hv)) m (o.good v hv)
  have seat := s.seat _ o.has
  have dh := (fixed _ ((Z i).disjoint _ (s.geo.boundary seat))).trans o.omitted
  rcases s.present_or_step o.sg pr good free seat dh with st | ⟨r,l,f,u,p⟩
  · exact .inl (Step.back fixed st)
  have eq : r = j := s.unique _ p.has _ o.has (Classical.byContradiction fun ne =>
    pr (s.geo.face.pair (s.seat _ p.has) seat ne) (p.omitted.trans dh.symm))
  subst r
  have matchB := Option.some.inj (p.full.symm.trans o.full)
  subst f
  exact .inr (p.obstacleData o.sg pr good free)

/-- The version for a trial confined to auxiliary branches. -/
theorem trial (pr : Proper G d)
    (fixed : ∀ v, (Z i).inside v = false → d v = c v)
    (_tip : d s.q = c s.q) (_keep : ∀ v, (Z j).inside v = true → d v = c v)
    (free : ∀ v, (Z i).inside v = true → d v ≠ h)
    (odd : OddAt G d (s.drop j)) :
    Nonempty (Step Z rank i c) ∨ s.Obstacle d h j b :=
  o.retry pr fixed free odd

end GoodBag.Layout.Obstacle
end KTreeGraph
