import Extension

/-!
A computable proper (k+1)-colouring from the graph and k. The input list
need not be in construction order. At each step we remove the first
vertex of current degree at most k, colour the remaining vertices, then
use the first available colour. We only need the degree bound for
induced subgraphs, so no reconstruction of an insertion order is required.
-/
namespace KTreeGraph

variable {k : Nat} {G : Graph} {L : List Nat}

namespace Greedy

def neighbors (G : Graph) (L : List Nat) (u : Nat) : List Nat :=
  L.filter (G.edge u)

/-- Both defaults make the algorithm total on arbitrary graph inputs.
They are never selected on a nonempty valid subproblem. -/
def pick (G : Graph) (k : Nat) (L : List Nat) : Nat :=
  (L.filter fun u => decide ((neighbors G L u).length ≤ k)).headD 0

def available (k : Nat) (used : List (Fin (k+1))) : Fin (k+1) :=
  ((List.finRange (k+1)).filter fun x => decide (x ∉ used)).headD 0

/-- Keep the computed assignment as a value at each return, so looking up
several neighbours does not rerun the recursive elimination. -/
structure Assignment (k : Nat) where
  color : Coloring (k+1)

@[noinline] private def save (k v : Nat) (x : Fin (k+1)) (c : Coloring (k+1)) : Assignment k :=
  ⟨fun y => if y = v then x else c y⟩

def paint (G : Graph) (k : Nat) : Nat → List Nat → Assignment k
  | 0, _ => ⟨fun _ => 0⟩
  | _+1, [] => ⟨fun _ => 0⟩
  | fuel+1, u :: us =>
    let L := u :: us
    let v := pick G k L
    let c := (paint G k fuel (L.erase v)).color
    let x := available k ((neighbors G L v).map c)
    save k v x c

private theorem first_mem {α : Type} {xs : List α} (d : α) (live : ∃ x, x ∈ xs) :
    xs.headD d ∈ xs := by
  cases xs with
  | nil => simp at live
  | cons x xs => exact .head _

theorem fresh {used : List (Fin (k+1))} (short : used.length ≤ k) :
    available k used ∉ used := by
  have exists_free : ∃ x : Fin (k+1), x ∉ used := by
    apply Classical.byContradiction
    intro none
    have sub : List.finRange (k+1) ⊆ used := fun x _ =>
      Classical.byContradiction fun miss => none ⟨x,miss⟩
    have le := (List.nodup_finRange _).length_le_of_subset sub
    rw [List.length_finRange] at le
    omega
  obtain ⟨x,hx⟩ := exists_free
  have live : ∃ y, y ∈ (List.finRange (k+1)).filter (fun y => decide (y ∉ used)) :=
    ⟨x,List.mem_filter.mpr ⟨List.mem_finRange x,decide_eq_true hx⟩⟩
  exact of_decide_eq_true (List.mem_filter.mp (first_mem 0 live)).2

end Greedy

/-- This holds for every nonempty induced subgraph, in any vertex order. -/
theorem KTree.low_degree (t : KTree k G) (nd : L.Nodup) (sub : L ⊆ G.verts)
    (live : L ≠ []) : ∃ u ∈ L, (Greedy.neighbors G L u).length ≤ k := by
  induction t with
  | @base s ns len =>
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil L live
    have m : u ∈ s := sub hu
    have below : Greedy.neighbors (complete s) L u ⊆ s.erase u := by
      intro y hy
      have adj := complete_adj.mp (List.mem_filter.mp hy).2
      exact ns.mem_erase_iff.mpr ⟨Ne.symm adj.2.2,adj.2.1⟩
    have le := List.Nodup.length_le_of_subset (nd.filter _) below
    rw [List.length_erase_of_mem m,len] at le
    exact ⟨u,hu,le⟩
  | @step H v s prev fresh face len ih =>
    by_cases mv : v ∈ L
    · have below : Greedy.neighbors (attach H v s) L v ⊆ s := by
        intro y hy
        exact (prev.new_neighbors fresh face y).mp (List.mem_filter.mp hy).2
      exact ⟨v,mv,Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) below) (Nat.le_of_eq len)⟩
    have old (y : Nat) (my : y ∈ L) : y ≠ v := fun eq => mv (eq ▸ my)
    have subH : L ⊆ H.verts := fun y my => (List.mem_cons.mp (sub my)).resolve_left (old y my)
    obtain ⟨u,hu,small⟩ := ih subH
    have below : Greedy.neighbors (attach H v s) L u ⊆ Greedy.neighbors H L u := by
      intro y hy
      obtain ⟨my,e⟩ := List.mem_filter.mp hy
      refine List.mem_filter.mpr ⟨my,?_⟩
      rcases attach_adj.mp e with e | e | e
      · exact e
      · exact (old u hu e.1).elim
      exact (old y my e.1).elim
    exact ⟨u,hu,Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) below) small⟩

namespace Greedy

theorem pick_spec (t : KTree k G) (nd : L.Nodup) (sub : L ⊆ G.verts)
    (live : L ≠ []) : pick G k L ∈ L ∧ (neighbors G L (pick G k L)).length ≤ k := by
  obtain ⟨u,hu,le⟩ := t.low_degree nd sub live
  have found : ∃ v, v ∈ L.filter (fun y => decide ((neighbors G L y).length ≤ k)) :=
    ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true le⟩⟩
  obtain ⟨mem,ok⟩ := List.mem_filter.mp (first_mem 0 found)
  exact ⟨mem,of_decide_eq_true ok⟩

theorem proper_on (t : KTree k G) (fuel : Nat) (nd : L.Nodup) (sub : L ⊆ G.verts)
    (enough : L.length ≤ fuel) :
    ∀ u ∈ L, ∀ v ∈ L, G.Adj u v → (paint G k fuel L).color u ≠ (paint G k fuel L).color v := by
  induction fuel generalizing L with
  | zero =>
    have eq : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [eq]
  | succ fuel ih =>
    cases L with
    | nil => simp
    | cons z zs =>
      let K := z :: zs
      let x := pick G k K
      let c := (paint G k fuel (K.erase x)).color
      let a := available k ((neighbors G K x).map c)
      obtain ⟨mx,le⟩ := pick_spec t nd sub (by simp)
      have shorter : (K.erase x).length ≤ fuel := by
        rw [List.length_erase_of_mem (show x ∈ K from mx)]
        change K.length ≤ fuel+1 at enough
        omega
      have prior := ih (nd.erase x) (fun _ m => sub (List.erase_subset m)) shorter
      have legal (v) (mv : v ∈ K) (edge : G.Adj x v) : a ≠ c v := by
        intro eq
        have short : ((neighbors G K x).map c).length ≤ k := by rw [List.length_map]; exact le
        exact fresh short (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨mv,edge⟩,eq.symm⟩)
      intro u mu v mv edge
      change (if u = x then a else c u) ≠ (if v = x then a else c v)
      by_cases ux : u = x
      · subst u
        rw [if_pos rfl, if_neg (Ne.symm (t.simple.ends edge).2.2)]
        exact legal v mv edge
      rw [if_neg ux]
      by_cases vx : v = x
      · subst v
        rw [if_pos rfl]
        exact Ne.symm (legal u mu (t.simple.symm edge))
      rw [if_neg vx]
      exact prior u (nd.mem_erase_iff.mpr ⟨ux,mu⟩) v (nd.mem_erase_iff.mpr ⟨vx,mv⟩) edge

/-- Only the edge test is queried during recursion. -/
theorem paint_congr {H : Graph} (same : G.edge = H.edge) (k fuel : Nat) (L : List Nat) :
    paint G k fuel L = paint H k fuel L := by
  induction fuel generalizing L with
  | zero => rfl
  | succ fuel ih =>
    cases L with
    | nil => rfl
    | cons u us =>
      simp only [paint,ih,pick,neighbors,same]
      rfl

end Greedy

/-- A proper colouring algorithm using only the vertex list, edge test and k. -/
def greedy (G : Graph) (k : Nat) : Coloring (k+1) :=
  (Greedy.paint G k G.verts.length G.verts).color

/-- The algorithm is correct for every vertex order, independently of
the construction witness and of the odd-colouring existence theorem. -/
theorem IsKTree.greedy_proper (t : IsKTree k G) : Proper G (greedy G k) := by
  obtain ⟨H,tree,perm,same⟩ := t
  have nd := perm.nodup_iff.mpr tree.simple.nodup
  have proper := Greedy.proper_on tree G.verts.length nd perm.subset (Nat.le_refl _)
  intro u v edge
  have h : H.Adj u v := by simpa only [Graph.Adj,← same] using edge
  obtain ⟨mu,mv,_⟩ := tree.simple.ends h
  unfold greedy
  rw [Greedy.paint_congr same]
  exact proper _ (perm.mem_iff.mpr mu) _ (perm.mem_iff.mpr mv) h

end KTreeGraph
