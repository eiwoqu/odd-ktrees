import Main
import Greedy

/-!
A computable form of the canonical test. This takes the vertex list
and the edge function, with no construction order or colouring input.
The mathematical specification assumes the graph is a k-tree.
-/
namespace KTreeGraph
variable {G : Graph} {k n : Nat}

/-- Run the open-neighbourhood test for every vertex in the list. -/
def rowsPass (G : Graph) (c : Coloring n) : Bool :=
  G.verts.all fun x => (List.finRange n).any fun i => multiplicity G c x i % 2 == 1

theorem rowsPass_iff (G : Graph) (c : Coloring n) :
    rowsPass G c = true ↔ AllOdd G c := by
  simp [rowsPass,AllOdd,OddAt,List.all_eq_true,List.any_eq_true]

def oddValue (G : Graph) (k : Nat) : Nat :=
  if rowsPass G (Greedy.paint G k G.verts.length G.verts).color then k+1 else k+2

theorem IsKTree.simple (t : IsKTree k G) : Simple G := by
  obtain ⟨H,tree,perm,same⟩ := t
  have sg := tree.simple
  refine ⟨perm.nodup_iff.mpr sg.nodup,?_,?_⟩
  · intro x y e
    rw [perm.mem_iff,perm.mem_iff]
    exact sg.ends (by simpa only [Graph.Adj,same] using e)
  intro x y e
  rw [Graph.Adj,same]
  exact sg.symm (by simpa only [Graph.Adj,same] using e)

theorem IsKTree.oddValue_correct (t : IsKTree k G) (pos : 0 < k) :
    Optimal G (oddValue G k) := by
  have test := t.exact_test pos t.greedy_proper
  unfold oddValue
  split
  · next h => exact test.1.mpr ((rowsPass_iff _ _).mp h)
  next h => exact test.2.mpr (fun all => h ((rowsPass_iff _ _).mpr all))

end KTreeGraph
