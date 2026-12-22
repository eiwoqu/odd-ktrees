import Orientation
import Root

/-!
A face root for the actual inclusion tree.  Selecting a leaf face lets us
derive the direction of every recursive call from Step.interior alone.
No condition on the list or the order chosen by a local solver is needed.
-/
namespace KTreeGraph.Incidence

open Composition

variable {k : Nat} {G : Graph} {B F : List Node} {r p t : Node}
  {i : Direction} {M : List Nat}

/-- A face with exactly one incident bag. -/
def LeafFace (B F : List Node) (r : Node) : Prop :=
  r ∈ F ∧ ∃ b ∈ B, incl r b ∧ ∀ v ∈ B, incl r v → v = b

theorem Growth.leaf_face (g : Growth k B F) (positive : 0 < k) :
    ∃ r, LeafFace B F r := by
  cases g with
  | @star b F _ size all =>
    obtain ⟨r,m⟩ := List.exists_mem_of_length_pos (show 0 < F.length by omega)
    exact ⟨r,m,b,.head _,all r m,fun _ h _ => List.mem_singleton.mp h⟩
  | @step B F N p b _ _ _ _ size _ _ leaves separate _ =>
    obtain ⟨r,m⟩ := List.exists_mem_of_length_pos (show 0 < N.length by omega)
    refine ⟨r,List.mem_append_left F m,b,.head _,leaves r m,?_⟩
    intro v h inc
    exact (List.mem_cons.mp h).resolve_right fun mv => separate r m v mv inc

def Live (B F : List Node) (i : Direction) : Prop :=
  ∃ x, Inside B F (node i.1) i.2 x

def Outward (B F : List Node) (r : Node) (i : Direction) : Prop :=
  Live B F i ∧ ¬ Route B F (node i.1) i.2 r

theorem Live.link (m : Live B F i) : Link B F (node i.1) i.2 :=
  let ⟨_,h⟩ := m
  h.first

theorem Atlas.leaf_empty (A : Atlas k G B F) (leaf : LeafFace B F r)
    (edge : Link B F p r) (x : Nat) : ¬Inside B F p r x := by
  obtain ⟨hr,b,_,_,only⟩ := leaf
  obtain ⟨mp,ip⟩ := A.face_out hr edge.symm
  intro h
  rcases (A.inside_split edge).mp h with ⟨a,off⟩ | ⟨v,ne,s⟩
  · exact off (ip a)
  obtain ⟨mv,iv⟩ := A.face_out hr s.first
  exact ne ((only _ mv iv).trans (only _ mp ip).symm)

theorem Atlas.equal_face (A : Atlas k G B F) (hr : r ∈ F) (ht : t ∈ F)
    (sub : incl r t) : r = t := by
  obtain ⟨u,cu,su,rfl⟩ := A.faces _ hr
  obtain ⟨v,_,sv,rfl⟩ := A.faces _ ht
  exact same_size cu.nodup (su.trans sv.symm) (fun _ h => sub h)

/-- A live direction pointing towards a leaf root necessarily contains
a vertex of the root. Otherwise the first face would equal the root. -/
theorem Atlas.outward_iff (A : Atlas k G B F) (leaf : LeafFace B F r)
    (live : Live B F i) :
    Outward B F r i ↔ ∀ x, Inside B F (node i.1) i.2 x → ¬r x := by
  constructor
  · exact fun o _ h m => o.2 (A.occurs h (.inr leaf.1) m)
  refine fun free => ⟨live,?_⟩
  intro route
  have sub : incl r (firstFace (node i.1) i.2) := by
    intro x m
    have px : node i.1 x := Classical.byContradiction fun off =>
      free x ⟨off,r,route,m⟩ m
    exact ⟨px,A.retained route px m⟩
  have eq := A.equal_face leaf.1 live.link.face sub
  have edge := live.link
  rcases edge with left | right
  · rw [first_left left.2.2] at eq
    exact A.away route eq
  rw [first_right right.2.2] at eq
  obtain ⟨x,inside⟩ := live
  exact A.leaf_empty (eq ▸ leaf) route.first x inside

/-- Closure is a consequence of the actual inclusion of interiors,
even when a step skips an intermediate face or permutes its children. -/
theorem Atlas.outward_child (A : Atlas k G B F) (tree : KTree k G)
    (leaf : LeafFace B F r) (o : Outward B F r i) {j : Direction} (m : Live B F j)
    (sub : ∀ x, (A.branch tree j).inside x = true → (A.branch tree i).inside x = true) :
    Outward B F r j := by
  apply (A.outward_iff leaf m).mpr
  intro x h
  exact (A.outward_iff leaf o.1).mp o x
    ((A.branch_iff tree).mp (sub x ((A.branch_iff tree).mpr h)))

/-- Strong induction restricted to the live directions pointing away
from the selected root. Empty directions are solved by the identity. -/
theorem Atlas.extend_outward (A : Atlas k G B F) (tree : KTree k G)
    (leaf : LeafFace B F r)
    (build : ∀ j, Outward B F r j → ∀ c : Coloring (k+2), Ready (A.branch tree j) c →
      Nonempty (Step (A.branch tree) (rank B F) j c))
    (o : Outward B F r i) (c : Coloring (k+2)) (ready : Ready (A.branch tree i) c) :
    ∃ d, Result (A.branch tree i) c d := by
  let Z := A.branch tree
  suffices ∀ b : Nat, ∀ j, rank B F j < b → Outward B F r j →
      ∀ e : Coloring (k+2), Ready (Z j) e → ∃ f, Result (Z j) e f from
    this _ _ (Nat.lt_succ_self _) o c ready
  intro b
  induction b with
  | zero => intro _ lt; omega
  | succ b ih =>
    intro j lt oj e re
    obtain ⟨s⟩ := build j oj e re
    have solve (l : Direction) (ml : l ∈ s.L) (a : Coloring (k+2)) (ra : Ready (Z l) a) :
        ∃ d, Result (Z l) a d := by
      by_cases live : Live B F l
      · exact ih l (Nat.lt_of_lt_of_le (s.smaller l ml) (Nat.le_of_lt_succ lt))
          (A.outward_child tree leaf oj live (s.interior l ml)) a ra
      exact ⟨a,ra.1,fun _ _ => rfl,ra.2.1,
        fun x hx => (live ⟨x,(A.branch_iff tree).mp hx⟩).elim⟩
    obtain ⟨d,p,good,fixed,done⟩ :=
      siblings Z tree.simple s.M s.L s.common s.apart s.proper s.front s.order solve
    have odd (v : Nat) (m : v ∈ (Z j).boundary ∨ (Z j).inside v = true) :
        OddAt G d v := by
      by_cases front : v ∈ s.M
      · exact good v front
      by_cases h : covers Z s.L v
      · exact done v h
      refine transport tree.simple ?_ fixed h front (s.complete v m h)
      rintro x y ⟨l,ml,hx⟩ no adj
      rw [← s.common l ml]
      exact (Z l).separate hx (Bool.eq_false_iff.mpr (fun hy => no ⟨l,ml,hy⟩)) adj
    refine ⟨d,p,?_,fun u m => odd u (.inl m),fun u m => odd u (.inr m)⟩
    intro u out
    refine (fixed u ?_).trans (s.fixed u out)
    rintro ⟨l,ml,h⟩
    exact Bool.eq_false_iff.mp out (s.interior l ml _ h)


/-- At a face all incident bags are reached directly. Using the root
itself as the excluded node excludes no neighbor. -/
theorem Atlas.root_full (A : Atlas k G B F) (tree : KTree k G) (root : node M ∈ F)
    (m : i ∈ children B F M (node M)) :
    ∃ d, (A.branch tree i).full = some d ∧ node d.face = node M ∧
      node (d.tip :: d.face) = i.2 := by
  have first := (mem_children.mp m).1
  have e := child_link m
  have endpt : FullEnd B F (node i.1) i.2 i.2 := by
    rw [first]
    exact ⟨e,.inl ⟨root,rfl⟩⟩
  obtain ⟨d,hd,eq⟩ := A.descriptor_some endpt
  have desc := (descriptor_spec hd).first
  rw [first,first_left (A.face_out root e).2] at desc
  exact ⟨d,hd,desc,eq⟩

theorem Atlas.root_outward (A : Atlas k G B F) (m : i ∈ children B F M (node M)) :
    Outward B F (node M) i := by
  obtain ⟨eq,_,live⟩ := mem_children.mp m
  exact ⟨by unfold Live; rw [eq]; exact live,fun route => A.away route (congrArg node eq.symm)⟩

/-- Start on any given face. Every branch misses the private colour
of a root vertex. Even after a previous sibling has changed root rows,
that colour is still on the face of each full branch. -/
theorem Atlas.start_at_face (A : Atlas k G B F) (tree : KTree k G)
    (positive : 0 < k) (root : node M ∈ F) (cl : Clique G M) (size : M.length = k)
    (solve : ∀ j ∈ children B F M (node M), ∀ c : Coloring (k+2),
      Ready (A.branch tree j) c → ∃ d, Result (A.branch tree j) c d) :
    OddColorable G (k+2) := by
  let L := children B F M (node M)
  let Z := A.branch tree
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0 < M.length by omega)
  obtain ⟨c,p,odd,one⟩ := tree.private_root positive (cl.subset ha)
  have common (j : Direction) (m : j ∈ L) : (Z j).boundary = M := (mem_children.mp m).1
  have good : goodOn G c M := by
    intro v hv
    by_cases e : v = a
    · exact e.symm ▸ odd
    exact tree.simple.oddAt_of_unique (cl.pair hv ha e)
      fun z hz => one z (tree.simple.ends hz).2.1
  have st (j : Direction) (m : j ∈ L) : stable (Z j) c := by
    have mem : a ∈ (Z j).boundary := by rw [common j m]; exact ha
    refine ⟨c a,?_,?_⟩
    · intro v hv eq
      have val := A.inside_mem ((A.branch_iff tree).mp hv)
      rw [one v val eq,(Z j).disjoint a mem] at hv
      contradiction
    intro b hb
    obtain ⟨d,hd,face,_⟩ := A.root_full tree root m
    have same : d = b := Option.some.inj (hd.symm.trans hb)
    subst b
    exact ⟨a,show node d.face a from face.symm ▸ (show node M a from ha),mem,rfl⟩
  have ord : Ordered Z c L := by
    generalize e : L = l
    cases l with
    | nil => trivial
    | cons j l =>
      refine ⟨(st j (e.symm ▸ List.mem_cons_self ..)).now,?_⟩
      intro u hu
      exact st u (by rw [e]; exact .tail _ hu)
  obtain ⟨d,pd,gd,_,done⟩ :=
    siblings Z tree.simple M L common (A.children_apart tree M (node M)) p good ord solve
  refine ⟨d,pd,?_⟩
  intro u hu
  by_cases m : u ∈ M
  · exact gd u m
  obtain ⟨t,h⟩ := A.inside_exists (.inr root) hu m
  exact done u ((A.cover_children tree).mpr ⟨t,(A.distinct h.first).symm,h⟩)

/-- A local refinement on live outward directions suffices. -/
theorem Atlas.from_outward (A : Atlas k G B F) (tree : KTree k G)
    (positive : 0 < k) (leaf : LeafFace B F r)
    (build : ∀ i, Outward B F r i → ∀ c : Coloring (k+2), Ready (A.branch tree i) c →
      Nonempty (Step (A.branch tree) (rank B F) i c)) :
    OddColorable G (k+2) := by
  obtain ⟨M,cl,sz,rfl⟩ := A.faces _ leaf.1
  exact A.start_at_face tree positive leaf.1 cl sz
    fun _ m => A.extend_outward tree leaf build (A.root_outward m)

/-- Local solvers may assume that the input direction is a genuine
link of the incidence tree and contributes at least one graph vertex. -/
theorem Atlas.from_live_steps (A : Atlas k G B F) (tree : KTree k G)
    (positive : 0 < k)
    (build : ∀ i, Live B F i → ∀ c : Coloring (k+2), Ready (A.branch tree i) c →
      Nonempty (Step (A.branch tree) (rank B F) i c)) :
    OddColorable G (k+2) := by
  obtain ⟨_,leaf⟩ := A.growth.leaf_face positive
  exact A.from_outward tree positive leaf fun i o => build i o.1

theorem Atlas.from_steps (A : Atlas k G B F) (tree : KTree k G) (positive : 0 < k)
    (build : ∀ i, ∀ c : Coloring (k+2), Ready (A.branch tree i) c →
      Nonempty (Step (A.branch tree) (rank B F) i c)) :
    OddColorable G (k+2) :=
  A.from_live_steps tree positive fun i _ => build i

end KTreeGraph.Incidence

namespace KTreeGraph
open Incidence Composition

/-- The incidence tree, its separators, ranks, initial colouring and
root are supplied by the reduction, leaving only outward local steps. -/
theorem KTree.from_atlas_steps {k : Nat} {G : Graph} (tree : KTree k G)
    (positive : 0 < k)
    (build : ∀ {B F}, ∀ A : Atlas k G B F, ∀ r, LeafFace B F r →
      ∀ i, Outward B F r i → ∀ c : Coloring (k+2), Ready (A.branch tree i) c →
      Nonempty (Step (A.branch tree) (rank B F) i c)) :
    OddColorable G (k+2) := by
  obtain ⟨B,F,A⟩ := exists_atlas tree
  obtain ⟨r,leaf⟩ := A.growth.leaf_face positive
  exact A.from_outward tree positive leaf (build A r leaf)

end KTreeGraph
