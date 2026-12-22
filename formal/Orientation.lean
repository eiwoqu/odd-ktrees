import Incidence
import Composition
import FullBag
import GoodBag

/-!
Directed components of the actual bag-face tree. We keep leaf faces:
the direction towards a leaf face contributes no vertices. All directions
are defined by paths, independently of the choice of a separating cut.
-/

namespace KTreeGraph.Incidence
open Composition

variable {k x y : Nat} {G : Graph} {B F : List Node} {p t u v w z a : Node}

/-- A tree edge, with its endpoints in either order. -/
def Link (B F : List Node) (p t : Node) : Prop :=
  (p ∈ F ∧ t ∈ B ∧ incl p t) ∨ (t ∈ F ∧ p ∈ B ∧ incl t p)

theorem Link.symm (e : Link B F p t) : Link B F t p := Or.symm e

theorem Link.source (e : Link B F p t) : p ∈ B ∨ p ∈ F :=
  e.elim (fun h => .inr h.1) (fun h => .inl h.2.1)

theorem Link.target (e : Link B F p t) : t ∈ B ∨ t ∈ F := e.symm.source

theorem Atlas.distinct (A : Atlas k G B F) (e : Link B F p t) : p ≠ t := by
  rintro rfl
  rcases e with h | h <;> exact A.disjoint h.2.1 h.1

/-- Reach a node by leaving p via t, without returning to p. -/
inductive Route (B F : List Node) (p t : Node) : Node → Prop
  | start (e : Link B F p t) : Route B F p t t
  | next {u v : Node} (r : Route B F p t u) (e : Link B F u v)
      (away : v ≠ p) : Route B F p t v

theorem Route.first (r : Route B F p t z) : Link B F p t := by
  induction r with
  | start e => exact e
  | next _ _ _ ih => exact ih

theorem Route.valid (r : Route B F p t z) : z ∈ B ∨ z ∈ F := by
  cases r with
  | start e => exact e.target
  | next _ e _ => exact e.target

theorem Atlas.away (A : Atlas k G B F) (r : Route B F p t z) : z ≠ p := by
  cases r with
  | start e => exact (A.distinct e).symm
  | next _ _ h => exact h

/-- Transport a property along the old symmetric/transitive walk API. -/
theorem Walk.propagate {X : Node} (walk : Walk B F X u v) (P : Node → Prop)
    (step : ∀ i j, Link B F i j → incl X i → incl X j → P i → P j) :
    P u ↔ P v := by
  induction walk with
  | stay => rfl
  | @edge f b hf hb inc keep =>
    have e : Link B F f b := .inl ⟨hf, hb, inc⟩
    exact ⟨step f b e keep (incl_trans keep inc), step b f e.symm (incl_trans keep inc) keep⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Atlas.route_exists (A : Atlas k G B F) (hp : p ∈ B ∨ p ∈ F)
    (hz : z ∈ B ∨ z ∈ F) (ne : z ≠ p) : ∃ t, Route B F p t z := by
  have h := (A.connected hp hz).propagate (fun u => u = p ∨ ∃ t, Route B F p t u)
  suffices z = p ∨ ∃ t, Route B F p t z from this.resolve_left ne
  refine (h ?_).mp (.inl rfl)
  intro i j e _ _ hi
  by_cases hj : j = p
  · exact .inl hj
  right
  rcases hi with rfl | ⟨a, r⟩
  · exact ⟨j, .start e⟩
  exact ⟨a, .next r e hj⟩

/-- This cut points along the specified edge. -/
structure DirectedCut (B F : List Node) (p t : Node) (S : Node → Prop) : Prop where
  yes : S t
  no : ¬ S p
  constant : ∀ i j, Link B F i j → ¬(i = p ∧ j = t) → ¬(i = t ∧ j = p) → (S i ↔ S j)

private theorem apart_pair {a b c d : Node} (h : ¬ (a = b ∧ c = d)) : a ≠ b ∨ c ≠ d := by
  by_cases e : a = b
  · exact .inr (fun z => h ⟨e, z⟩)
  exact .inl e

theorem Atlas.directed_cut (A : Atlas k G B F) (e : Link B F p t) :
    ∃ S, DirectedCut B F p t S := by
  rcases e with ⟨hp, ht, inc⟩ | ⟨ht, hp, inc⟩
  · obtain ⟨R, h, n, const⟩ := A.bridge hp ht inc
    refine ⟨fun i => ¬ R i, n, fun no => no h, ?_⟩
    intro i j l d c
    apply not_congr
    rcases l with ⟨hi, hj, hsub⟩ | ⟨hj, hi, hsub⟩
    · exact const i hi j hj hsub (apart_pair d)
    exact (const j hj i hi hsub (Or.symm (apart_pair c))).symm
  obtain ⟨R, h, n, const⟩ := A.bridge ht hp inc
  refine ⟨R, h, n, ?_⟩
  intro i j l d c
  rcases l with ⟨hi, hj, hsub⟩ | ⟨hj, hi, hsub⟩
  · exact const i hi j hj hsub (apart_pair c)
  exact (const j hj i hi hsub (Or.symm (apart_pair d))).symm

theorem Atlas.route_cut (A : Atlas k G B F) {S : Node → Prop}
    (cut : DirectedCut B F p t S) (r : Route B F p u z) : S z ↔ u = t := by
  induction r with
  | start e =>
    by_cases h : u = t
    · subst u
      exact iff_of_true cut.yes rfl
    exact iff_of_false (fun sy => cut.no ((cut.constant p u e (fun d => h d.2)
      (fun d => (A.distinct e) d.2.symm)).mpr sy)) h
  | next r e away ih =>
    exact (cut.constant _ _ e (fun d => A.away r d.1) (fun d => away d.2)).symm.trans ih

theorem Atlas.route_unique (A : Atlas k G B F) (r : Route B F p t z)
    (s : Route B F p u z) : t = u := by
  obtain ⟨_, cut⟩ := A.directed_cut s.first
  exact (A.route_cut cut r).mp ((A.route_cut cut s).mpr rfl)

/-- A vertex cannot disappear on the first edge and then return. -/
theorem Atlas.retained (A : Atlas k G B F) (r : Route B F p t z)
    (px : p x) (zx : z x) : t x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨S, cut⟩ := A.directed_cut r.first
  have h := (A.vertex_walk r.first.source r.valid px zx).propagate S
  refine cut.no ((h ?_).mpr ((A.route_cut cut r).mpr rfl))
  intro i j l xi xj
  have hi : i x := xi rfl
  have hj : j x := xj rfl
  exact (cut.constant _ _ l (fun e => no (e.2 ▸ hj)) (fun e => no (e.1 ▸ hi))).mp

/-- A graph vertex in a direction, omitting the whole source clique. -/
def Inside (B F : List Node) (p t : Node) (x : Nat) : Prop :=
  ¬ p x ∧ ∃ z, Route B F p t z ∧ z x

theorem Inside.first (h : Inside B F p t x) : Link B F p t :=
  let ⟨_, _, r, _⟩ := h
  r.first

theorem Inside.at_node (e : Link B F p t) (tx : t x) (off : ¬p x) :
    Inside B F p t x := ⟨off, t, .start e, tx⟩

theorem Atlas.vertex_bag (A : Atlas k G B F) (m : x ∈ G.verts) :
    ∃ z ∈ B, z x := by
  have cl : Clique G [x] := by
    refine ⟨by simp, ?_, ?_⟩
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact m
    intro y z hy hz ne
    exact (ne ((List.mem_singleton.mp hy).trans (List.mem_singleton.mp hz).symm)).elim
  obtain ⟨z, hz, inc⟩ := A.cover _ cl
  exact ⟨z, hz, inc (.head _)⟩

theorem Atlas.on_graph (A : Atlas k G B F) (hz : z ∈ B ∨ z ∈ F) (zx : z x) :
    x ∈ G.verts :=
  hz.elim (fun m => (A.bags z m).inside zx) (fun m => (A.faces z m).inside zx)

theorem Atlas.inside_mem (A : Atlas k G B F) (h : Inside B F p t x) :
    x ∈ G.verts := by
  obtain ⟨_, _, r, zx⟩ := h
  exact A.on_graph r.valid zx

theorem Atlas.inside_exists (A : Atlas k G B F) (hp : p ∈ B ∨ p ∈ F)
    (m : x ∈ G.verts) (off : ¬p x) : ∃ t, Inside B F p t x := by
  obtain ⟨z, hz, zx⟩ := A.vertex_bag m
  obtain ⟨t, r⟩ := A.route_exists hp (.inl hz) (fun e => off (e ▸ zx))
  exact ⟨t, off, z, r, zx⟩

/-- All occurrences of an off-source vertex are in the same component. -/
theorem Atlas.occurs (A : Atlas k G B F) (h : Inside B F p t x)
    (hz : z ∈ B ∨ z ∈ F) (zx : z x) : Route B F p t z := by
  obtain ⟨off, u, r, ux⟩ := h
  apply ((A.vertex_walk r.valid hz ux zx).propagate (Route B F p t) ?_).mp r
  intro i j e _ xj ri
  have jx : j x := xj rfl
  exact ri.next e (fun eq => off (eq ▸ jx))

theorem Atlas.inside_unique (A : Atlas k G B F)
    (h : Inside B F p t x) (g : Inside B F p u x) : t = u := by
  obtain ⟨_, _, r, zx⟩ := g
  exact A.route_unique (A.occurs h r.valid zx) r

/-- A neighbour of an interior point is either in the same region or
on its first face. This also rules out the omitted vertex at a source bag. -/
theorem Atlas.neighbor (A : Atlas k G B F) (tree : KTree k G)
    (h : Inside B F p t x) (xy : G.Adj x y) : Inside B F p t y ∨ (p y ∧ t y) := by
  obtain ⟨z, hz, zx, zy⟩ := A.edge_in_bag tree xy
  have r := A.occurs h (.inl hz) zx
  by_cases py : p y
  · exact .inr ⟨py, A.retained r py zy⟩
  exact .inl ⟨py, z, r, zy⟩

theorem Atlas.isolated (A : Atlas k G B F) (tree : KTree k G)
    (h : Inside B F p t x) (g : Inside B F p u y) (ne : t ≠ u) : x ≠ y ∧ ¬G.Adj x y := by
  refine ⟨fun eq => ne (A.inside_unique (eq ▸ h) g), ?_⟩
  intro adj
  rcases A.neighbor tree h adj with same | face
  · exact ne (A.inside_unique same g)
  exact g.1 face.1

/-- A directed edge followed by any non-returning direction. -/
theorem Atlas.prepend_route (A : Atlas k G B F) (e : Link B F p t)
    (ne : u ≠ p) (r : Route B F t u z) : Route B F p t z := by
  induction r with
  | start f => exact .next (.start e) f ne
  | next r f away ih =>
    apply ih.next f
    intro eq
    exact ne (A.route_unique (.next r f away) (eq.symm ▸ Route.start e.symm))

theorem Atlas.subregion (A : Atlas k G B F) (e : Link B F p t)
    (ne : u ≠ p) (h : Inside B F t u x) : Inside B F p t x := by
  obtain ⟨off, z, r, zx⟩ := h
  have s := A.prepend_route e ne r
  exact ⟨fun px => off (A.retained s px zx), z, s, zx⟩

/-- At t, the incoming direction accounts for exactly the opposite
side of the cut, with neither side counting the separating face. -/
theorem Atlas.reverse_side (A : Atlas k G B F) (e : Link B F p t)
    (m : x ∈ G.verts) :
    Inside B F p t x ↔ ¬(p x ∧ t x) ∧ ¬Inside B F t p x := by
  constructor
  · intro h
    refine ⟨fun g => h.1 g.1, ?_⟩
    intro rev
    obtain ⟨z, hz, zx⟩ := A.vertex_bag m
    have r := A.occurs h (.inl hz) zx
    have s := A.occurs rev (.inl hz) zx
    obtain ⟨S, cut⟩ := A.directed_cut e
    have back : DirectedCut B F t p (fun i => ¬ S i) :=
      ⟨cut.no, fun hh => hh cut.yes, fun i j l a b => not_congr (cut.constant i j l b a)⟩
    exact ((A.route_cut back s).mpr rfl) ((A.route_cut cut r).mpr rfl)
  rintro ⟨off, no⟩
  by_cases tx : t x
  · exact .at_node e tx (fun px => off ⟨px, tx⟩)
  obtain ⟨u, h⟩ := A.inside_exists e.target m tx
  exact A.subregion e (fun eq => no (eq ▸ h)) h

/-- Exact recursive decomposition. At a face the first disjunct is
empty, and at a bag it is precisely its newly introduced vertex. -/
theorem Atlas.inside_split (A : Atlas k G B F) (e : Link B F p t) :
    Inside B F p t x ↔ (t x ∧ ¬p x) ∨ ∃ u, u ≠ p ∧ Inside B F t u x := by
  constructor
  · intro h
    by_cases tx : t x
    · exact .inl ⟨tx, h.1⟩
    obtain ⟨u, g⟩ := A.inside_exists e.target (A.inside_mem h) tx
    exact .inr ⟨u, fun eq => ((A.reverse_side e (A.inside_mem h)).mp h).2 (eq ▸ g), g⟩
  rintro (⟨tx, off⟩ | ⟨u, ne, h⟩)
  · exact .at_node e tx off
  exact A.subregion e ne h

/-- The first face in either orientation. -/
def firstFace (p t : Node) : Node := fun x => p x ∧ t x

theorem first_left (inc : incl p t) : firstFace p t = p := by
  funext x
  exact propext ⟨And.left, fun px => ⟨px, inc px⟩⟩

theorem first_right (inc : incl t p) : firstFace p t = t := by
  funext x
  exact propext ⟨And.right, fun tx => ⟨inc tx, tx⟩⟩

theorem Link.face (e : Link B F p t) : firstFace p t ∈ F := by
  rcases e with h | h
  · rw [first_left h.2.2]
    exact h.1
  rw [first_right h.2.2]
  exact h.1

/-- The omitted vertex and an extensional description of its face. -/
theorem Atlas.omission (A : Atlas k G B F) (hp : p ∈ F) (ht : t ∈ B)
    (inc : incl p t) : ∃ q, t q ∧ ¬p q ∧ ∀ y, p y ↔ t y ∧ y ≠ q := by
  obtain ⟨s, cs, sz, rfl⟩ := A.bags _ ht
  obtain ⟨l, cl, len, rfl⟩ := A.faces _ hp
  obtain ⟨q, hq, eq⟩ := codim_one cs.nodup cl.nodup
    (sz.trans (congrArg Nat.succ len.symm)) (fun _ h => inc h)
  rw [eq]
  refine ⟨q, hq, fun h => (cs.nodup.mem_erase_iff.mp h).1 rfl, ?_⟩
  intro y
  exact cs.nodup.mem_erase_iff.trans and_comm

theorem Atlas.face_out (A : Atlas k G B F) (hp : p ∈ F) (e : Link B F p t) :
    t ∈ B ∧ incl p t := e.elim And.right (fun h => (A.disjoint h.2.1 hp).elim)

theorem Atlas.bag_out (A : Atlas k G B F) (hp : p ∈ B) (e : Link B F p t) :
    t ∈ F ∧ incl t p :=
  e.elim (fun h => (A.disjoint hp h.1).elim) (fun h => ⟨h.1, h.2.2⟩)

/-- A full bag is reached either directly from a face, or across a
face with exactly one forward bag. Leaf faces have no such endpoint. -/
def FullEnd (B F : List Node) (p t b : Node) : Prop :=
  Link B F p t ∧ ((p ∈ F ∧ t = b) ∨
    (t ∈ F ∧ Link B F t b ∧ b ≠ p ∧ ∀ u, Link B F t u → u ≠ p → u = b))

theorem Atlas.full_edge (A : Atlas k G B F) (h : FullEnd B F p t a) :
    a ∈ B ∧ incl (firstFace p t) a ∧
    ∀ x, Inside B F p t x ↔ Inside B F (firstFace p t) a x := by
  obtain ⟨e, path⟩ := h
  rcases path with ⟨hp, rfl⟩ | ⟨ht, et, ne, only⟩
  · obtain ⟨hb, inc⟩ := A.face_out hp e
    rw [first_left inc]
    exact ⟨hb, inc, fun _ => Iff.rfl⟩
  have tp := (A.face_out ht e.symm).2
  rw [first_right tp]
  obtain ⟨ha, inc⟩ := A.face_out ht et
  refine ⟨ha, inc, fun x => ⟨?_, A.subregion e ne⟩⟩
  intro g
  rcases (A.inside_split e).mp g with bad | ⟨u, diff, r⟩
  · exact (bad.2 (tp bad.1)).elim
  exact only u r.first diff ▸ r

theorem Atlas.full_unique (A : Atlas k G B F) (h : FullEnd B F p t a)
    (g : FullEnd B F p t u) : a = u := by
  rcases h.2 with ⟨hp, rfl⟩ | ⟨ht, _, _, only⟩ <;>
    rcases g.2 with ⟨hp', rfl⟩ | ⟨ht', e, ne, _⟩
  · rfl
  · exact (A.disjoint (A.face_out hp h.1).1 ht').elim
  · exact (A.disjoint (A.face_out hp' h.1).1 ht).elim
  exact (only u e ne).symm

/-- A concrete witness for the optional descriptor carried by a zone. -/
structure FullSpec (k : Nat) (G : Graph) (B F : List Node) (p t : Node)
    (d : Full) : Prop where
  endpoint : FullEnd B F p t (node (d.tip :: d.face))
  face : Clique G d.face
  size : d.face.length = k
  first : node d.face = firstFace p t
  fresh : d.tip ∉ d.face

theorem Atlas.full_spec_exists (A : Atlas k G B F) (h : FullEnd B F p t a) :
    ∃ d, FullSpec k G B F p t d := by
  obtain ⟨s, cl, len, eq⟩ := A.faces _ h.1.face
  obtain ⟨hb, inc, _⟩ := A.full_edge h
  obtain ⟨q, aq, no, desc⟩ := A.omission h.1.face hb inc
  have id : a = node (q :: s) := by
    funext y
    apply propext
    change a y ↔ y ∈ q :: s
    rw [List.mem_cons]
    change a y ↔ y = q ∨ node s y
    rw [← eq, desc]
    constructor
    · intro ay
      by_cases e : y = q
      · exact .inl e
      exact .inr ⟨ay, e⟩
    rintro (rfl | g)
    · exact aq
    exact g.1
  refine ⟨⟨s, q⟩, id ▸ h, cl, len, eq.symm, ?_⟩
  exact fun m => no (eq.symm ▸ (show node s q from m))

noncomputable def descriptor (k : Nat) (G : Graph) (B F : List Node) (p t : Node) :
    Option Full := by
  classical
  exact if h : ∃ d, FullSpec k G B F p t d then some h.choose else none

theorem descriptor_spec {d : Full} (h : descriptor k G B F p t = some d) :
    FullSpec k G B F p t d := by
  unfold descriptor at h
  split at h
  · rename_i g
    exact Option.some.inj h ▸ g.choose_spec
  contradiction

theorem Atlas.descriptor_some (A : Atlas k G B F) (h : FullEnd B F p t a) :
    ∃ d, descriptor k G B F p t = some d ∧ node (d.tip :: d.face) = a := by
  have g := A.full_spec_exists h
  exact ⟨g.choose, by simp [descriptor, g], A.full_unique g.choose_spec.endpoint h⟩

/-- The first component records the order of the boundary vertices.
In particular, at a bag all child boundaries can be exactly q :: T. -/
abbrev Direction := List Nat × Node

noncomputable def marked (B F : List Node) (p t : Node) (x : Nat) : Bool := by
  classical
  exact decide (Inside B F p t x)

theorem marked_iff : marked B F p t x = true ↔ Inside B F p t x := by
  classical
  simp [marked]

noncomputable def Atlas.zoneOn (A : Atlas k G B F) (tree : KTree k G)
    (M : List Nat) (t : Node) : Zone G where
  boundary := M
  inside := marked B F (node M) t
  separate := by
    intro x y hx hy xy
    exact ((A.neighbor tree (marked_iff.mp hx) xy).resolve_left
      (fun h => Bool.eq_false_iff.mp hy (marked_iff.mpr h))).1
  disjoint := fun _ m => Bool.eq_false_iff.mpr fun h => (marked_iff.mp h).1 m
  full := descriptor k G B F (node M) t

noncomputable def Atlas.branch (A : Atlas k G B F) (tree : KTree k G)
    (i : Direction) : Zone G := A.zoneOn tree i.1 i.2

variable {i j l : Direction} {M T : List Nat} {d : Full}

theorem Atlas.branch_iff (A : Atlas k G B F) (tree : KTree k G) :
    (A.branch tree i).inside x = true ↔ Inside B F (node i.1) i.2 x := marked_iff

theorem Atlas.branch_full (A : Atlas k G B F) (tree : KTree k G)
    (h : (A.branch tree i).full = some d) :
    FullSpec k G B F (node i.1) i.2 d := descriptor_spec h

theorem Atlas.geometry (A : Atlas k G B F) (tree : KTree k G)
    (h : (A.branch tree i).full = some d) :
    FullBag.Geometry (A.branch tree i) d.face d.tip := by
  have spec := A.branch_full tree h
  obtain ⟨hb, inc, eq⟩ := A.full_edge spec.endpoint
  obtain ⟨s, cl, _, same⟩ := A.bags _ hb
  have tip : node (d.tip :: d.face) d.tip := .head _
  have fresh : ¬ firstFace (node i.1) i.2 d.tip := by
    rw [← spec.first]
    exact spec.fresh
  have face (u : Nat) (hu : u ∈ d.face) : firstFace (node i.1) i.2 u := by
    rw [← spec.first]
    exact hu
  refine ⟨h, spec.face, (A.branch_iff tree).mpr ((eq _).mpr
    (.at_node (.inl ⟨spec.endpoint.1.face, hb, inc⟩) tip fresh)),
    fun u hu => (face u hu).1, ?_, ?_⟩
  · intro u hu
    have keep := inc (face u hu)
    rw [same] at tip keep
    exact cl.pair tip keep (fun e => spec.fresh (e.symm ▸ hu))
  intro u v yes no adj
  have f := (A.neighbor tree ((A.branch_iff tree).mp yes) adj).resolve_left
    (fun hv => Bool.eq_false_iff.mp no ((A.branch_iff tree).mpr hv))
  exact (show node d.face v from spec.first.symm ▸ f)

/-- The finite node inventory. -/
theorem Atlas.inventory (A : Atlas k G B F) : (B ++ F).Nodup :=
  List.pairwise_append.mpr ⟨A.growth.counts.1, A.growth.counts.2.1,
    fun _ hb _ hf eq => A.disjoint hb (eq.symm ▸ hf)⟩

noncomputable def neighbors (B F : List Node) (p : Node) : List Node := by
  classical
  exact (B ++ F).filter fun t => decide (Link B F p t)

theorem mem_neighbors : t ∈ neighbors B F p ↔ Link B F p t := by
  classical
  simp only [neighbors, List.mem_filter, List.mem_append, decide_eq_true_eq]
  exact ⟨And.right, fun e => ⟨e.target, e⟩⟩

theorem Atlas.neighbors_nodup (A : Atlas k G B F) (p : Node) :
    (neighbors B F p).Nodup := by
  classical
  exact A.inventory.filter _

/-- Only nonempty forward directions are scheduled. -/
noncomputable def children (B F : List Node) (M : List Nat) (prev : Node) :
    List Direction := by
  classical
  exact ((neighbors B F (node M)).filter fun u =>
    decide (u ≠ prev ∧ ∃ x, Inside B F (node M) u x)).map fun u => (M, u)

theorem mem_children :
    j ∈ children B F M p ↔ j.1 = M ∧ j.2 ≠ p ∧ ∃ x, Inside B F (node M) j.2 x := by
  classical
  rcases j with ⟨L, u⟩
  simp only [children, List.mem_map, List.mem_filter, mem_neighbors,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨v, ⟨_, ne, live⟩, rfl, rfl⟩
    exact ⟨rfl, ne, live⟩
  rintro ⟨rfl, ne, y, h⟩
  exact ⟨u, ⟨h.first, ne, y, h⟩, rfl, rfl⟩

theorem child_link (m : j ∈ children B F M p) :
    Link B F (node M) j.2 := by
  obtain ⟨_, _, _, h⟩ := mem_children.mp m
  exact h.first

theorem Atlas.children_nodup (A : Atlas k G B F) (M : List Nat) (p : Node) :
    (children B F M p).Nodup := by
  classical
  unfold children
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ ((A.neighbors_nodup (node M)).filter _)
  intro u v ne eq
  exact ne (congrArg Prod.snd eq)

theorem Atlas.child_separate (A : Atlas k G B F) (tree : KTree k G)
    (mj : j ∈ children B F M p) (ml : l ∈ children B F M p) (ne : j ≠ l)
    (x : Nat) (h : (A.branch tree j).inside x = true) :
    (A.branch tree l).inside x = false := by
  apply Bool.eq_false_iff.mpr
  intro g
  have hj := (A.branch_iff tree).mp h
  have hl := (A.branch_iff tree).mp g
  have eq := (mem_children.mp mj).1.trans (mem_children.mp ml).1.symm
  rw [eq] at hj
  exact ne (Prod.ext eq (A.inside_unique hj hl))

theorem Atlas.children_apart (A : Atlas k G B F) (tree : KTree k G)
    (M : List Nat) (p : Node) : Apart (A.branch tree) (children B F M p) :=
  List.Pairwise.imp_of_mem (fun {_ _} h g => A.child_separate tree h g) (A.children_nodup M p)

theorem Atlas.cover_children (A : Atlas k G B F) (tree : KTree k G) :
    covers (A.branch tree) (children B F M p) x ↔
      ∃ u, u ≠ p ∧ Inside B F (node M) u x := by
  constructor
  · rintro ⟨j, mj, hj⟩
    have h := (A.branch_iff tree).mp hj
    rw [(mem_children.mp mj).1] at h
    exact ⟨j.2, (mem_children.mp mj).2.1, h⟩
  rintro ⟨u, ne, h⟩
  exact ⟨(M,u), mem_children.mpr ⟨rfl, ne, x, h⟩, (A.branch_iff tree).mpr h⟩

noncomputable def destinations (B F : List Node) (p t : Node) : List Node := by
  classical
  exact (B ++ F).filter fun z => decide (Route B F p t z)

theorem mem_destinations : z ∈ destinations B F p t ↔ Route B F p t z := by
  classical
  simp only [destinations, List.mem_filter, List.mem_append, decide_eq_true_eq]
  exact ⟨And.right, fun r => ⟨r.valid, r⟩⟩

/-- Counting nodes makes even a step through a face strictly decreasing. -/
noncomputable def rank (B F : List Node) (i : Direction) : Nat :=
  (destinations B F (node i.1) i.2).length

theorem Atlas.decrease (A : Atlas k G B F) (e : Link B F p t) (ne : u ≠ p) :
    (destinations B F t u).length < (destinations B F p t).length := by
  classical
  have nd : (t :: destinations B F t u).Nodup :=
    List.nodup_cons.mpr ⟨fun h => A.away (mem_destinations.mp h) rfl, A.inventory.filter _⟩
  have sub : t :: destinations B F t u ⊆ destinations B F p t := by
    intro z m
    rcases List.mem_cons.mp m with rfl | h
    · exact mem_destinations.mpr (.start e)
    exact mem_destinations.mpr (A.prepend_route e ne (mem_destinations.mp h))
  exact nd.length_le_of_subset sub

theorem Atlas.child_smaller (A : Atlas k G B F)
    (e : Link B F (node i.1) i.2) (eq : node M = i.2)
    (m : j ∈ children B F M (node i.1)) : rank B F j < rank B F i := by
  unfold rank
  rw [(mem_children.mp m).1, eq]
  exact A.decrease e (mem_children.mp m).2.1

theorem Atlas.full_smaller (A : Atlas k G B F)
    (h : FullEnd B F (node i.1) i.2 (node M))
    (m : j ∈ children B F M (firstFace (node i.1) i.2)) :
    rank B F j < rank B F i := by
  obtain ⟨e, path⟩ := h
  rcases path with ⟨hp, eq⟩ | ⟨ht, et, ne, _⟩
  · rw [first_left (A.face_out hp e).2] at m
    exact A.child_smaller e eq.symm m
  rw [first_right (A.face_out ht e.symm).2] at m
  unfold rank
  rw [(mem_children.mp m).1]
  exact Nat.lt_trans (A.decrease et (mem_children.mp m).2.1) (A.decrease e ne)

/-- Exact strict-descendant partition at either kind of full endpoint. -/
theorem Atlas.strict_cover (A : Atlas k G B F) (tree : KTree k G)
    (h : (A.branch tree i).full = some d) :
    FullBag.strict (A.branch tree i) d.tip x = true ↔
      covers (A.branch tree) (children B F (d.tip :: d.face) (node d.face)) x := by
  have spec := A.branch_full tree h
  obtain ⟨hb, inc, eq⟩ := A.full_edge spec.endpoint
  have e : Link B F (firstFace (node i.1) i.2) (node (d.tip :: d.face)) :=
    .inl ⟨spec.endpoint.1.face, hb, inc⟩
  simp only [FullBag.strict, Bool.and_eq_true, bne_iff_ne, A.branch_iff tree, eq,
    A.cover_children tree, spec.first]
  rw [A.inside_split e]
  constructor
  · rintro ⟨g, ne⟩
    apply g.resolve_left
    rintro ⟨m, no⟩
    rw [← spec.first] at no
    exact no ((List.mem_cons.mp m).resolve_left ne)
  intro g
  refine ⟨.inr g, ?_⟩
  obtain ⟨_, _, z⟩ := g
  intro equal
  exact z.1 (List.mem_cons.mpr (.inl equal))

/-- The label of a direction out of a bag is the omitted vertex. -/
noncomputable def dropped (j : Direction) : Nat := by
  classical
  exact if h : ∃ x, x ∈ j.1 ∧ ¬j.2 x then h.choose else 0

theorem Atlas.drop_spec (A : Atlas k G B F) (bag : node M ∈ B)
    (m : j ∈ children B F M p) :
    dropped j ∈ M ∧ ¬j.2 (dropped j) ∧
    ∀ v, j.2 v ↔ v ∈ M ∧ v ≠ dropped j := by
  obtain ⟨hf, inc⟩ := A.bag_out bag (child_link m)
  obtain ⟨q, hq, no, eq⟩ := A.omission hf bag inc
  have ex : ∃ x, x ∈ j.1 ∧ ¬j.2 x := by
    rw [(mem_children.mp m).1]
    exact ⟨q, hq, no⟩
  have choice := ex.choose_spec
  have chosen : ex.choose ∈ M := by rw [← (mem_children.mp m).1]; exact choice.1
  have id : ex.choose = q := Classical.byContradiction fun ne =>
    choice.2 ((eq _).mpr ⟨chosen, ne⟩)
  simp only [dropped, dif_pos ex, id]
  exact ⟨hq, no, eq⟩

theorem Atlas.drop_unique (A : Atlas k G B F) (bag : node M ∈ B)
    (mj : j ∈ children B F M p) (ml : l ∈ children B F M p)
    (eq : dropped j = dropped l) : j = l := by
  refine Prod.ext ((mem_children.mp mj).1.trans (mem_children.mp ml).1.symm) ?_
  funext x
  apply propext
  rw [(A.drop_spec bag mj).2.2, (A.drop_spec bag ml).2.2, eq]

theorem Atlas.drop_unseen (A : Atlas k G B F) (tree : KTree k G)
    (bag : node M ∈ B) (mj : j ∈ children B F M p)
    (h : (A.branch tree j).inside x = true) : ¬ G.Adj (dropped j) x := by
  intro adj
  have hx := (A.branch_iff tree).mp h
  rw [(mem_children.mp mj).1] at hx
  obtain ⟨m, no, _⟩ := A.drop_spec bag mj
  rcases A.neighbor tree hx (tree.simple.symm adj) with g | f
  · exact g.1 m
  exact no f.2

theorem Atlas.child_face (A : Atlas k G B F) (tree : KTree k G)
    (bag : node M ∈ B) (mj : j ∈ children B F M p)
    (h : (A.branch tree j).full = some d) :
    ∀ v, v ∈ d.face ↔ v ∈ M ∧ v ≠ dropped j := by
  have eq := (A.branch_full tree h).first
  rw [(mem_children.mp mj).1, first_right (A.bag_out bag (child_link mj)).2] at eq
  intro v
  change node d.face v ↔ _
  rw [eq]
  exact (A.drop_spec bag mj).2.2 v

theorem Atlas.drop_seat (A : Atlas k G B F) (tree : KTree k G)
    (h : (A.branch tree i).full = some d)
    (m : j ∈ children B F (d.tip :: d.face) (node d.face)) : dropped j ∈ d.face := by
  have spec := A.branch_full tree h
  have bag := (A.full_edge spec.endpoint).1
  obtain ⟨seat, _, eq⟩ := A.drop_spec bag m
  apply (List.mem_cons.mp seat).resolve_left
  intro same
  apply (mem_children.mp m).2.1
  funext v
  apply propext
  rw [eq, same]
  change (v ∈ d.tip :: d.face ∧ v ≠ d.tip) ↔ v ∈ d.face
  exact ⟨fun g => (List.mem_cons.mp g.1).resolve_left g.2,
    fun g => ⟨.tail _ g, fun e => spec.fresh (e ▸ g)⟩⟩

/-- All graph and order hypotheses of the bag algorithm come from
the atlas. No row, colour or recursive success is an input here. -/
noncomputable def Atlas.goodLayout (A : Atlas k G B F) (tree : KTree k G)
    (h : (A.branch tree i).full = some d) :
    GoodBag.Layout (A.branch tree) (rank B F) i where
  T := d.face
  q := d.tip
  L := children B F (d.tip :: d.face) (node d.face)
  drop := dropped
  geo := A.geometry tree h
  nd := A.children_nodup _ _
  common := fun _ m => (mem_children.mp m).1
  separate := fun _ mj _ ml => A.child_separate tree mj ml
  inside := fun j m _ hx => (A.strict_cover tree h).mpr ⟨j, m, hx⟩
  cover := fun _ hx => (A.strict_cover tree h).mp hx
  smaller := by
    intro j m
    have spec := A.branch_full tree h
    rw [spec.first] at m
    exact A.full_smaller spec.endpoint m
  seat := fun _ m => A.drop_seat tree h m
  unique := fun _ mj _ ml =>
    A.drop_unique (A.full_edge (A.branch_full tree h).endpoint).1 mj ml
  unseen := fun _ m _ =>
    A.drop_unseen tree (A.full_edge (A.branch_full tree h).endpoint).1 m
  shape := fun _ mj _ hd =>
    ⟨A.geometry tree hd, A.child_face tree (A.full_edge (A.branch_full tree h).endpoint).1 mj hd⟩

/-- Rooting at a bag, each interior vertex determines a first forward
bag across the selected face, even if there are many such bags. -/
theorem Atlas.first_bag (A : Atlas k G B F) (bag : p ∈ B)
    (hx : Inside B F p t x) :
    ∃ b ∈ B, b ≠ p ∧ incl t b ∧ Inside B F t b x := by
  obtain ⟨face, tp⟩ := A.bag_out bag hx.first
  rcases (A.inside_split hx.first).mp hx with bad | ⟨b, ne, hb⟩
  · exact (bad.2 (tp bad.1)).elim
  obtain ⟨mem, inc⟩ := A.face_out face hb.first
  exact ⟨b, mem, ne, inc, hb⟩

end KTreeGraph.Incidence
