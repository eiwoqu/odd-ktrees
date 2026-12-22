import Original

/-!
A small executable regression suite. No theorem imports this module.
-/
open KTreeGraph

private def exercise (label : String) (G : Graph) (k expected : Nat) : IO Unit := do
  let value := oddValue G k
  unless value == expected do
    throw (IO.userError s!"unexpected oddValue for {label}")
  let some ⟨n,c⟩ := optimalColoring G k
    | throw (IO.userError s!"no witness for {label}")
  unless n == value && Witness.check G c do
    throw (IO.userError s!"bad certificate for {label}")
  IO.println s!"{label} k={k} optimum={n} vertices={G.verts} colors={G.verts.map (fun v => (c v).val)}"

def main : IO Unit := do
  exercise "sparse-labels" (complete [17,3,101]) 2 3
  for k in [1:11] do
    let g := Sharp.exampleGraph k
    exercise "clique" (complete (List.range (k+1))) k (k+1)
    exercise "sharp" g k (k+2)
    unless (findOdd g (k+1)).isNone do
      throw (IO.userError s!"unexpected smaller palette for k={k}")
  let g := Sharp.exampleGraph 6
  exercise "reordered" {g with verts := g.verts.reverse} 6 8
  -- All entries involving an unlisted vertex are deliberately true.
  let names := g.verts.reverse
  let e := fun x y => if x ∈ names ∧ y ∈ names then g.edge x y else true
  let some ⟨n,c⟩ := KashimaOzeki.solve names e 6
    | throw (IO.userError "no result for the final adjacency table")
  unless n == 8 && Witness.check g c do
    throw (IO.userError "unexpected result for the final adjacency table")
  IO.println "PASS: 22 optimal witnesses, 10 smaller-palette rejections and an unmasked input table."
