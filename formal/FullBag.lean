import Composition
import Tree

/-!
Full intersections with zero tip row, R286 §§2, 5 and 7.

The first two results require only a clique and a description of the old
neighbours of q. A Zone with the stated full-intersection geometry then
supplies a proper recolouring, the blocking dichotomy and the exclusion
of an exceptional child for the successful wholesale replacement.
-/

namespace KTreeGraph.FullBag

open Blockers Separator Composition

variable {G : Graph} {n q : Nat} {T : List Nat} {c : Coloring n} {h : Fin n}
  {R : Nat → Bool} {Z : Zone G}

/-- Every incoming face colour has odd multiplicity among the neighbours
of q in R. This is deduced from the old neighbours, not a parity input. -/
theorem odd_inside (sg : Simple G) (face : Clique G T) (p : Proper G c)
    (old : ∀ u, G.Adj q u ∧ R u = false ↔ u ∈ T)
    (blank : row G c q = zero) {x : Nat} (hx : x ∈ T) :
    region G c R q (c x).val = true := by
  have single : parity G.verts (fun u => u == x) = true := by
    unfold parity
    rw [← List.count_eq_countP, sg.nodup.count, if_pos (face.subset hx)]
    rfl
  have decomp : (fun u => G.edge q u && decide ((c u).val = (c x).val)) =
      (fun u => (u == x) ^^ (R u && G.edge q u && decide ((c u).val = (c x).val))) := by
    funext u
    by_cases eq : u = x
    · subst u
      obtain ⟨edge, out⟩ := (old x).mpr hx
      change G.edge q x = true at edge
      simp [out,edge]
    have ux : (u == x) = false := by simp [eq]
    cases hu : R u with
    | true => simp [ux]
    | false =>
      have ne : ¬(G.edge q u = true ∧ (c u).val = (c x).val) := by
        rintro ⟨e,ec⟩
        exact p (face.pair ((old u).mp ⟨e,hu⟩) hx eq) (Fin.ext ec)
      simp [ux]
      exact fun ha hb => ne ⟨ha,hb⟩
  have z := congrFun blank (c x).val
  unfold row at z
  rw [decomp, parity_xor, single] at z
  change (true ^^ region G c R q (c x).val) = false at z
  simpa using z

/-- In particular the new row is exactly h+x, including all coordinates
outside that pair. No assumption about the other rows is needed. -/
theorem zero_tip (sg : Simple G) (face : Clique G T) (p : Proper G c)
    (old : ∀ u, G.Adj q u ∧ R u = false ↔ u ∈ T)
    (blank : row G c q = zero) {x : Nat} (hx : x ∈ T) (avoid : c x ≠ h) :
    let d := replace c R (c x).val h
    row G d q = pair h.val (c x).val ∧ OddAt G d q := by
  have eq : row G (replace c R (c x).val h) q = pair h.val (c x).val := by
    rw [replacement_row, odd_inside sg face p old blank hx, blank]
    funext i
    simp [change,zero]
  refine ⟨eq,odd_iff.mpr ?_⟩
  rw [eq]
  exact witnessed (pair_last (fun e => avoid (Fin.ext e)))

/-- The attachment is through T even when the boundary also contains
one old vertex outside T. R consists of all interior vertices except q. -/
def strict (Z : Zone G) (q : Nat) : Nat → Bool := fun u => Z.inside u && u != q

structure Geometry (Z : Zone G) (T : List Nat) (q : Nat) : Prop where
  full : Z.full = some ⟨T,q⟩
  face : Clique G T
  tip : Z.inside q = true
  boundary : T ⊆ Z.boundary
  joined : ∀ u ∈ T, G.Adj q u
  attach : ∀ ⦃u v⦄, Z.inside u = true → Z.inside v = false → G.Adj u v → v ∈ T

theorem Geometry.old (g : Geometry Z T q) (sg : Simple G) (u : Nat) :
    G.Adj q u ∧ strict Z q u = false ↔ u ∈ T := by
  constructor
  · rintro ⟨e,h⟩
    have ne := Ne.symm (sg.ends e).2.2
    exact g.attach g.tip (by simpa [strict,ne] using h) e
  · intro hu
    exact ⟨g.joined u hu,by simp [strict,Z.disjoint u (g.boundary hu)]⟩

/-- A colour absent on the face and on the branch cannot appear at
any neighbour of a strict descendant. -/
theorem Geometry.clear (g : Geometry Z T q)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, Z.inside u = true → c u ≠ h) :
    Clear G c (strict Z q) h := by
  intro u v inU e
  simp only [strict, Bool.and_eq_true] at inU
  cases hv : Z.inside v with
  | true => exact free v hv
  | false => exact absent v (g.attach inU.1 hv e)

def trial (Z : Zone G) (q : Nat) (c : Coloring n) (h : Fin n) (x : Nat) :=
  replace c (strict Z q) (c x).val h

/-- Everything required at the new bag upon a successful trial. -/
structure Success (Z : Zone G) (T : List Nat) (q : Nat) (c : Coloring n)
    (h : Fin n) (x : Nat) : Prop where
  seat : x ∈ T
  proper : Proper G (trial Z q c h x)
  front : goodOn G (trial Z q c h x) (q :: T)
  fixed : ∀ u, strict Z q u = false → trial Z q c h x u = c u
  avoids : ∀ u, strict Z q u = true → trial Z q c h x u ≠ c x
  tipRow : row G (trial Z q c h x) q = pair h.val (c x).val

def AllBlocked (Z : Zone G) (T : List Nat) (q : Nat) (c : Coloring n) (h : Fin n) : Prop :=
  (∀ x ∈ T, ∃ v ∈ T, ¬OddAt G (trial Z q c h x) v) ∧
  ∃ π f, Matching T (T.map fun u => (c u).val) π f ∧ ∀ v ∈ T,
    π v ≠ (c v).val ∧ row G c v = pair h.val (π v) ∧
    region G c (strict Z q) v (π v) = true

theorem trial_or_blocking (sg : Simple G) (g : Geometry Z T q)
    (p : Proper G c) (good : goodOn G c Z.boundary)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, Z.inside u = true → c u ≠ h)
    (blank : row G c q = zero) :
    (∃ x, Success Z T q c h x) ∨ AllBlocked Z T q c h := by
  by_cases ex : ∃ x ∈ T, goodOn G (trial Z q c h x) T
  · obtain ⟨x,hx,hgood⟩ := ex
    obtain ⟨eq,oq⟩ := zero_tip sg g.face p (g.old sg) blank hx (absent x hx)
    refine .inl ⟨x,hx,proper_replace sg p (g.clear absent free) _,?_,
      fun _ hu => outside hu,?_,eq⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | mem
      · exact oq
      exact hgood v mem
    · intro u hu he
      have diff : h.val ≠ (c x).val := fun e => absent x hx (Fin.ext e.symm)
      exact omitted (c := c) hu diff (congrArg Fin.val he)
  have failed (x : Nat) (hx : x ∈ T) : ∃ v ∈ T, ¬OddAt G (trial Z q c h x) v := by
    apply Classical.byContradiction
    intro none
    exact ex ⟨x,hx,fun v hv => Classical.byContradiction fun bad => none ⟨v,hv,bad⟩⟩
  exact .inr ⟨failed,blocked_clique g.face p absent (fun v hv => good v (g.boundary hv)) failed⟩

/-- In the failed case, nonexceptionality of the input forces the
non-neighbour used in the second part of §5. -/
theorem AllBlocked.non_neighbor (g : Geometry Z T q)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, Z.inside u = true → c u ≠ h)
    (blank : row G c q = zero) (ok : ¬exceptional Z c h)
    (blocked : AllBlocked Z T q c h) :
    ∃ u, strict Z q u = true ∧ ¬G.Adj u q := by
  apply Classical.byContradiction
  intro none
  apply ok
  refine ⟨⟨T,q⟩,g.full,free q g.tip,absent,fun odd => odd_iff.mp odd blank,blocked.1,?_⟩
  intro u hu une
  have diff : u ≠ q := une
  exact Classical.byContradiction fun no => none ⟨u,by simp [strict,hu,diff],no⟩

/-- If an odd coordinate at a face vertex is neither the missing colour
nor a colour of that face, the actual exceptional predicate is false. -/
theorem exclude_by_coordinate {Y : Zone G} {a : Fin n} {i : Nat}
    (p : Proper G c) (hit : row G c q i = true) (diff : i ≠ a.val)
    (shape : ∀ b, Y.full = some b → Clique G b.face ∧ q ∈ b.face ∧
      goodOn G c b.face ∧ ∀ v ∈ b.face, (c v).val ≠ i) :
    ¬exceptional Y c a := by
  rintro ⟨b,hb,_,absent,_,fail,_⟩
  obtain ⟨face,hq,good,out⟩ := shape b hb
  obtain ⟨π,_,m,eq⟩ := blocked_clique face p absent good fail
  have neq : i ≠ π q := by
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (m.image q hq)
    exact fun e => out v hv (ev.trans e.symm)
  rw [(eq q hq).2.1,pair_other diff neq] at hit
  contradiction

/-- An outgoing full face is a clique in the new bag and contains q.
Nothing about its rows or future solution is assumed. -/
def Child (Z Y : Zone G) (T : List Nat) (q : Nat) : Prop :=
  (∀ u, Y.inside u = true → strict Z q u = true) ∧
  ∀ b, Y.full = some b → Clique G b.face ∧ q ∈ b.face ∧ b.face ⊆ q :: T

variable {x : Nat} {Y : Zone G}

theorem Success.usable (s : Success Z T q c h x) (g : Geometry Z T q)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, Z.inside u = true → c u ≠ h)
    (child : Child Z Y T q) :
    (∀ u, Y.inside u = true → trial Z q c h x u ≠ c x) ∧
    ¬exceptional Y (trial Z q c h x) (c x) := by
  have ne : h.val ≠ (c x).val := fun e => absent x s.seat (Fin.ext e.symm)
  refine ⟨fun u hu => s.avoids u (child.1 u hu),?_⟩
  apply exclude_by_coordinate (q := q) (i := h.val) s.proper _ ne
  · intro b hb
    obtain ⟨cl,hq,sub⟩ := child.2 b hb
    refine ⟨cl,hq,fun v hv => s.front v (sub hv),?_⟩
    intro v hv eq
    have hbag := sub hv
    rcases List.mem_cons.mp hbag with e | hm
    · subst v
      rw [s.fixed q (by simp [strict])] at eq
      exact free q g.tip (Fin.ext eq)
    · rw [s.fixed v (by simp [strict,Z.disjoint v (g.boundary hm)])] at eq
      exact absent v hm (Fin.ext eq)
  · rw [s.tipRow,pair_first ne]

/-- A remaining child is stable whenever every possible full face keeps
the trial vertex x. Non-full children satisfy the condition vacuously. -/
theorem Success.delay (s : Success Z T q c h x) (g : Geometry Z T q)
    (child : Child Z Y T q) (common : Y.boundary = q :: T)
    (keep : ∀ b, Y.full = some b → x ∈ b.face) :
    stable Y (trial Z q c h x) := by
  refine ⟨c x,fun u hu => s.avoids u (child.1 u hu),?_⟩
  intro b hb
  refine ⟨x,keep b hb,common.symm ▸ List.mem_cons_of_mem q s.seat,?_⟩
  exact s.fixed x (by simp [strict,Z.disjoint x (g.boundary s.seat)])

variable {I : Type} {B : I → Zone G} {rank : I → Nat} {i : I}

/-- A list of outgoing branches covering exactly the strict descendants.
The possible full branch omitting x is put first. This structure contains
only graph, rank and ordering data, with no colouring or recursive result. -/
structure Layout (B : I → Zone G) (rank : I → Nat) (i : I)
    (T : List Nat) (q x : Nat) (L : List I) : Prop where
  common : ∀ j ∈ L, (B j).boundary = q :: T
  apart : Apart B L
  child : ∀ j ∈ L, Child (B i) (B j) T q
  cover : ∀ u, strict (B i) q u = true → covers B L u
  smaller : ∀ j ∈ L, rank j < rank i
  delayed : ∀ j ∈ L.tail, ∀ b, (B j).full = some b → x ∈ b.face

/-- The successful case gives an actual nonrecursive Step of Composition,
including the old boundary outside the face. -/
theorem Success.step {L : List I} (s : Success (B i) T q c h x)
    (sg : Simple G) (g : Geometry (B i) T q)
    (good : goodOn G c (B i).boundary)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, (B i).inside u = true → c u ≠ h)
    (lay : Layout B rank i T q x L) :
    Nonempty (Step B rank i c) := by
  have fixed (u : Nat) (hu : (B i).inside u = false) :
      trial (B i) q c h x u = c u := s.fixed u (by simp [strict,hu])
  refine ⟨⟨trial (B i) q c h x,q :: T,L,s.proper,fixed,lay.common,lay.apart,
    ?_,lay.smaller,s.front,?_,?_⟩⟩
  · intro j hj u hu
    have hh := (lay.child j hj).1 u hu
    simp only [strict,Bool.and_eq_true] at hh
    exact hh.1
  · intro u hu uncov
    rcases hu with bd | mem
    · by_cases ht : u ∈ T
      · exact s.front u (List.mem_cons_of_mem q ht)
      exact transport (R := fun y => (B i).inside y = true) sg
        (fun _ _ hin out edge => g.attach hin (Bool.eq_false_iff.mpr out) edge)
        (fun y out => fixed y (Bool.eq_false_iff.mpr out))
        (Bool.eq_false_iff.mp ((B i).disjoint u bd)) ht (good u bd)
    · have uq : u = q := Classical.byContradiction fun ne =>
        uncov (lay.cover u (by simp [strict,mem,ne]))
      subst u
      exact s.front q (.head _)
  · cases L with
    | nil => trivial
    | cons j js =>
      refine ⟨⟨c x,s.usable g absent free (lay.child j (.head _))⟩,?_⟩
      intro l hl
      exact s.delay g (lay.child l (.tail j hl)) (lay.common l (.tail j hl))
        (lay.delayed l hl)

/-- Either a wholesale replacement gives the local Step, or the actual
blocking permutation and a non-neighbour below the tip are obtained.
The layout premise is geometric and is needed only for successful trials. -/
theorem step_or_obstruction (sg : Simple G) (g : Geometry (B i) T q)
    (p : Proper G c) (good : goodOn G c (B i).boundary)
    (absent : ∀ v ∈ T, c v ≠ h) (free : ∀ u, (B i).inside u = true → c u ≠ h)
    (blank : row G c q = zero) (ok : ¬exceptional (B i) c h)
    (layout : ∀ x ∈ T, ∃ L, Layout B rank i T q x L) :
    Nonempty (Step B rank i c) ∨
    (AllBlocked (B i) T q c h ∧ ∃ u, strict (B i) q u = true ∧ ¬G.Adj u q) := by
  rcases trial_or_blocking sg g p good absent free blank with ⟨x,hx⟩ | fail
  · obtain ⟨_,lay⟩ := layout x hx.seat
    exact .inl (hx.step sg g good absent free lay)
  · exact .inr ⟨fail,fail.non_neighbor g absent free blank ok⟩

end KTreeGraph.FullBag

namespace KTreeGraph.FullBag

open Blockers Separator Composition
variable {G : Graph} {n q : Nat} {T : List Nat} {c : Coloring n} {h : Fin n}
    {Z : Zone G}

/-- In the universal-tip situation of §7 every strict descendant sees
the colour of the tip exactly once, under *any* proper colouring.
The exterior, other than T, is excluded by the separator. -/
theorem universal_descendants (sg : Simple G) (g : Geometry Z T q)
    (universal : ∀ u, Z.inside u = true → u ≠ q → G.Adj u q)
    (p : Proper G c) {u : Nat} (hu : Z.inside u = true) (ne : u ≠ q) :
    OddAt G c u := by
  apply sg.oddAt_of_unique (universal u hu ne)
  intro v e col
  apply Classical.byContradiction
  intro vq
  cases hv : Z.inside v with
  | true => exact p (universal v hv vq) col
  | false => exact p (g.joined v (g.attach hu hv e)) col.symm

/-- In §7 any choice of incoming face colour restores the entire
interior. The damaged boundary rows, if any, must be dealt with by the
auxiliary move elsewhere. No claim of automatic boundary safety is made. -/
theorem universal_repair (sg : Simple G) (g : Geometry Z T q)
    (universal : ∀ u, Z.inside u = true → u ≠ q → G.Adj u q)
    (p : Proper G c) (absent : ∀ v ∈ T, c v ≠ h)
    (free : ∀ u, Z.inside u = true → c u ≠ h)
    (blank : row G c q = zero) {x : Nat} (hx : x ∈ T) :
    let d := trial Z q c h x
    Proper G d ∧ (∀ u, strict Z q u = false → d u = c u) ∧
      row G d q = pair h.val (c x).val ∧
      ∀ u, Z.inside u = true → OddAt G d u := by
  have pr : Proper G (trial Z q c h x) := proper_replace sg p (g.clear absent free) _
  obtain ⟨eq,oq⟩ := zero_tip sg g.face p (g.old sg) blank hx (absent x hx)
  refine ⟨pr,fun _ hu => outside hu,eq,?_⟩
  intro u hu
  by_cases ne : u = q
  · subst u; exact oq
  exact universal_descendants sg g universal pr hu ne

end KTreeGraph.FullBag
