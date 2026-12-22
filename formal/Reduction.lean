import RootAtlas
import FaceAtlas
import ZeroFinish
import Multi
import Sole
import OddCount

/-!
A complete local induction. Each occupied outgoing face is one child.
Working even at bags with at most one child dispenses with the long-arm
and partial-intersection reductions of the paper.
-/
namespace KTreeGraph
open Incidence Composition Separator Blockers
variable {k : Nat} {G : Graph} {B F : List Node} {i : Direction}
    {c : Coloring (k+2)}

theorem Incidence.Atlas.refine (A : Atlas k G B F) (tree : KTree k G)
    (hk : 3 ≤ k) (ready : Ready (A.branch tree i) c) :
    Nonempty (Step (A.branch tree) (rank B F) i c) := by
  classical
  cases hd : (A.branch tree i).full with
  | none => exact A.face_step tree hk hd ready
  | some d =>
    let L := A.goodLayout tree hd
    have sz : L.T.length = k := (A.branch_full tree hd).size
    rcases L.classify tree.simple (by omega) (by omega) ready with
      done | ⟨h,free,_,hard | ⟨j,l,b,u,p⟩⟩
    · exact done
    · obtain ⟨s⟩ := GoodBag.lock tree.simple ready.1 ready.2.1 free hard
      exact s.close tree
    have o := p.obstacleData tree.simple ready.1 ready.2.1 free
    have size : 3 ≤ b.face.length := by rw [(A.branch_full tree p.full).size]; exact hk
    obtain ⟨f,r⟩ := A.reference tree hd o
    by_cases blank : row G f (L.drop j) = zero
    · by_cases only : ∀ t ∈ L.L, t ≠ j → t = l
      · rcases r.odd_or_step o size p.aux p.different only blank with done | odd
        · exact done
        exact r.sole o tree p.aux p.different only blank odd
      have more : ∃ m ∈ L.L, m ≠ j ∧ m ≠ l := Classical.byContradiction fun no =>
        only fun m mm mj => Classical.byContradiction fun ne => no ⟨m,mm,mj,ne⟩
      obtain ⟨m,mm,mj,ml⟩ := more
      exact r.multi o tree size blank p.aux p.different mm mj ml.symm
    exact r.baseline_good o size (odd_iff.mpr blank)

/-- General upper bound, with no input certificate or decomposition. -/
theorem KTree.large (tree : KTree k G) (hk : 3 ≤ k) : OddColorable G (k+2) := by
  apply tree.from_atlas_steps (by omega)
  intro B F A _ _ i _ c ready
  exact A.refine tree hk ready

end KTreeGraph
