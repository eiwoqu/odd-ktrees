import Face
import SeparatorSwap

/-!
Section 3 on the graph. Directions use their own finite index type B.
All parity data are computed from G. The birth order is only used on the
outgoing directions, where every earlier neighbourhood is a clique.
-/
namespace KTreeGraph.FaceStep
open Composition Blockers Separator KTreeGraph.LocalRepair
open FaceSplit (Branches Bits dot one other on)

variable {G : Graph} {n : Nat} {c d : Coloring n} {h : Fin n} {M : List Nat}
  {B I : Type} {Z : I → Zone G} {i : I} {rank : I → Nat}
  {J : Branches B} {child : B → I} {depth : Nat → Nat}

structure Geometry (Z : I → Zone G) (rank : I → Nat) (i : I) (M : List Nat)
    (J : Branches B) (child : B → I) (depth : Nat → Nat) : Prop where
  face : Clique G M
  inhabited : ∃ t, t ∈ M
  retained : M ⊆ (Z i).boundary
  common : ∀ j, (Z (child j)).boundary = M
  first : ∀ j b, (Z (child j)).full = some b → M ⊆ b.face
  smaller : ∀ j, rank (child j) < rank i
  apart : ∀ j k, j ≠ k → ∀ u, (Z (child j)).inside u = true → (Z (child k)).inside u = false
  cover : ∀ u, (Z i).inside u = true ↔ ∃ j, (Z (child j)).inside u = true
  starts : ∀ j, ∃ u, (Z (child j)).inside u = true ∧ ∀ t ∈ M, G.Adj t u
  earlier : ∀ u, (Z i).inside u = true → ∀ t ∈ M, depth t < depth u
  strict : ∀ u, (Z i).inside u = true → ∀ v, G.Adj u v → depth u ≠ depth v
  clique : ∀ u, (Z i).inside u = true → ∀ v w, G.Adj u v → G.Adj u w →
    depth v < depth u → depth w < depth u → v ≠ w → G.Adj v w

/-- The union of the selected branches. The xor is an ordinary union
because no vertex belongs to two directions. -/
def mask (Z : I → Zone G) (J : Branches B) (child : B → I) (s : Bits B) (u : Nat) :=
  dot J.ids (fun j => (Z (child j)).inside u) s

private theorem sum_mask (Z : I → Zone G) (L : List B) (child : B → I)
    (s : Bits B) (c : Coloring n) (v x : Nat) :
    region G c (fun u => dot L (fun j => (Z (child j)).inside u) s) v x =
    dot L (fun j => region G c (Z (child j)).inside v x) s := by
  induction L with
  | nil => exact parity_of_false (fun _ _ => by simp [dot])
  | cons j L ih =>
    cases e : s j
    · simpa only [dot, e, Bool.and_false, Bool.false_xor] using ih
    have eq (u : Nat) :
        (dot (j :: L) (fun k => (Z (child k)).inside u) s &&
           G.edge v u && decide ((c u).val = x)) =
        (((Z (child j)).inside u && G.edge v u && decide ((c u).val = x)) ^^
           (dot L (fun k => (Z (child k)).inside u) s && G.edge v u &&
              decide ((c u).val = x))) := by
      simp only [dot, e, Bool.and_true, Bool.and_xor_distrib_right]
    unfold region at ih ⊢
    rw [funext eq, parity_xor, ih, dot, e, Bool.and_true]

variable (g : Geometry Z rank i M J child depth)
include g

private theorem sub {u : Nat} {j : B} (a : (Z (child j)).inside u = true) :
    (Z i).inside u = true := (g.cover u).mpr ⟨j,a⟩

private theorem mem {u : Nat} {j : B} (a : (Z (child j)).inside u = true) (s : Bits B) :
    mask Z J child s u = s j := by
  classical
  have eq : (fun k => (Z (child k)).inside u) = one j := by
    funext k
    by_cases e : k = j
    · subst k; simp [one,a]
    simp [one,e,g.apart j k (Ne.symm e) u a]
  have comm (L : List B) : dot L (one j) s = dot L s (one j) := by
    induction L with
    | nil => rfl
    | cons k L ih => rw [dot,dot,ih,Bool.and_comm]
  unfold mask
  rw [eq,comm,FaceSplit.dot_one]

private theorem out {u : Nat} (a : (Z i).inside u = false) (s : Bits B) :
    mask Z J child s u = false := by
  have eq : (fun k => (Z (child k)).inside u) = FaceSplit.off := by
    funext k
    exact Bool.eq_false_iff.mpr fun hx => by have := sub g hx; simp [a] at this
  unfold mask
  rw [eq,FaceSplit.off_dot]

private theorem all_mask : mask Z J child on = (Z i).inside := by
  funext u
  cases hu : (Z i).inside u
  · exact out g hu _
  · obtain ⟨j,m⟩ := (g.cover u).mp hu
    exact mem g m on

private theorem selected {s : Bits B} {u : Nat} (hu : mask Z J child s u = true) :
    ∃ j, (Z (child j)).inside u = true ∧ s j = true := by
  cases e : (Z i).inside u
  · simp [out g e] at hu
  obtain ⟨j,m⟩ := (g.cover u).mp e
  exact ⟨j, m, (mem g m s).symm.trans hu⟩

private theorem separate {s : Bits B} {u v : Nat} (hu : mask Z J child s u = true)
    (hv : mask Z J child s v = false) (e : G.Adj u v) : v ∈ M := by
  obtain ⟨j,m,js⟩ := selected g hu
  rw [← g.common j]
  apply (Z (child j)).separate m _ e
  exact Bool.eq_false_iff.mpr fun w => by rw [mem g w, js] at hv; contradiction

private theorem finish (sg : Simple G) (good : goodOn G c (Z i).boundary)
    (pd : Proper G d) (fixed : ∀ u, (Z i).inside u = false → d u = c u)
    (front : goodOn G d M)
    (missing : ∀ j, ∃ t ∈ M, ∀ u, (Z (child j)).inside u = true → d u ≠ c t) :
    Nonempty (Step Z rank i c) := by
  have stableAll (k : I) (hk : k ∈ J.ids.map child) : stable (Z k) d := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨t,ht,free⟩ := missing j
    exact ⟨c t,free,fun b hb => ⟨t,g.first j b hb ht,by rw [g.common]; exact ht,
      fixed t ((Z i).disjoint _ (g.retained ht))⟩⟩
  have order : Ordered Z d (J.ids.map child) := by
    generalize J.ids.map child = L at stableAll ⊢
    cases L with
    | nil => trivial
    | cons k L => exact ⟨(stableAll k (.head _)).now, fun j hj => stableAll j (.tail _ hj)⟩
  refine ⟨⟨d,M,J.ids.map child,pd,fixed,?_,?_,?_,?_,front,?_,order⟩⟩
  · intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    exact g.common j
  · apply List.pairwise_map.mpr
    exact J.unique.imp (fun {j k} ne => g.apart j k ne)
  · intro k hk u m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    exact sub g m
  · intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    exact g.smaller j
  · intro u hu off
    have absent : ¬(Z i).inside u = true := by
      intro a
      obtain ⟨j,m⟩ := (g.cover u).mp a
      exact off ⟨child j,List.mem_map.mpr ⟨j,J.cover j,rfl⟩,m⟩
    by_cases t : u ∈ M
    · exact front u t
    apply transport (R := fun v => (Z i).inside v = true) sg _
      (fun v h => fixed v (Bool.eq_false_iff.mpr h)) absent t (good u (hu.resolve_right absent))
    intro x y a b e
    rw [← all_mask g] at a b
    exact separate g a (Bool.eq_false_iff.mpr b) e

omit g in
private theorem max_mem (L : List Nat) (P : Nat → Prop) (d : Nat → Nat)
    (ex : ∃ u ∈ L, P u) : ∃ u ∈ L, P u ∧ ∀ v ∈ L, P v → d v ≤ d u := by
  induction L with
  | nil => simp at ex
  | cons y ys ih =>
    by_cases e : ∃ u ∈ ys, P u
    · obtain ⟨u,hu,pu,bound⟩ := ih e
      by_cases best : P y ∧ d u < d y
      · refine ⟨y,.head _,best.1,?_⟩
        intro v hv pv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Nat.le_refl _
        exact Nat.le_trans (bound v hv pv) (Nat.le_of_lt best.2)
      refine ⟨u,.tail _ hu,pu,?_⟩
      intro v hv pv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.le_of_not_lt fun lt => best ⟨pv,lt⟩
      exact bound v hv pv
    obtain ⟨v,hv,pv⟩ := ex
    have unique (u : Nat) (hu : u ∈ y :: ys) (pu : P u) : u = y :=
      (List.mem_cons.mp hu).resolve_right fun m => e ⟨u,m,pu⟩
    exact ⟨v,hv,pv,fun w hw pw => by rw [unique w hw pw,unique v hv pv]; exact Nat.le_refl _⟩

/-- Increasing paths provide the entire descendant side of a birth face. -/
inductive Desc (G : Graph) (depth : Nat → Nat) (u : Nat) : Nat → Prop where
  | root : Desc G depth u u
  | next {y z : Nat} (prev : Desc G depth u y) (edge : G.Adj y z)
      (lt : depth y < depth z) : Desc G depth u z

private theorem desc_in {u y : Nat} {j : B} (start : (Z (child j)).inside u = true)
    (path : Desc G depth u y) : (Z (child j)).inside y = true := by
  induction path with
  | root => exact start
  | @next v w _ e lt ih =>
    cases hw : (Z (child j)).inside w
    · have mw := (Z (child j)).separate ih hw e
      rw [g.common] at mw
      exact (Nat.lt_asymm lt (g.earlier v (sub g ih) w mw)).elim
    · rfl

private theorem desc_cut (sg : Simple G) {u y z : Nat} {j : B}
    (start : (Z (child j)).inside u = true)
    (path : Desc G depth u y) (off : ¬Desc G depth u z) (edge : G.Adj y z) :
    G.Adj u z ∧ depth z < depth u := by
  induction path with
  | root =>
    exact ⟨edge,Nat.lt_of_not_ge fun le =>
      off (.next .root edge (Nat.lt_of_le_of_ne le (g.strict u (sub g start) z edge)))⟩
  | @next v w path e lt ih =>
    have inside := sub g (desc_in g start (.next path e lt))
    have earlier : depth z < depth w := Nat.lt_of_not_ge fun le =>
      off (.next (.next path e lt) edge (Nat.lt_of_le_of_ne le (g.strict w inside z edge)))
    exact ih (g.clique w inside v z (sg.symm e) edge lt earlier (fun eq => off (eq ▸ path)))

omit g in
private theorem desc_depth {u y : Nat} (path : Desc G depth u y) :
    y = u ∨ depth u < depth y := by
  induction path with
  | root => exact .inl rfl
  | next _ _ lt ih =>
    right
    rcases ih with rfl | h
    · exact lt
    exact Nat.lt_trans h lt

/-- Reuse the separator-side row formula by orienting the cut so that
its parent part is the increasing path component rooted at u. -/
private theorem deepest (sg : Simple G) (j : B) {t : Nat} (mt : t ∈ M) :
    ∃ (u : Nat) (W : Zone G), G.Adj t u ∧ SeparatorSwap.parent W u = true ∧
      (∀ y, SeparatorSwap.parent W y = true → (Z (child j)).inside y = true) ∧
      (∀ y, G.Adj t y → SeparatorSwap.parent W y = true → y = u) ∧
      (∀ y z, G.Adj y z → SeparatorSwap.parent W y = true →
        SeparatorSwap.parent W z = false → G.Adj u z ∧ (z = t ∨ G.Adj t z)) := by
  classical
  obtain ⟨r,hr,seed⟩ := g.starts j
  obtain ⟨u,_,⟨hu,adj⟩,last⟩ := max_mem G.verts
    (fun v => (Z (child j)).inside v = true ∧ G.Adj t v) depth
    ⟨r,(sg.ends (seed t mt)).2.1,hr,seed t mt⟩
  let F := G.verts.filter fun z => G.edge u z && decide (depth z < depth u)
  have inF (z : Nat) : z ∈ F ↔ G.Adj u z ∧ depth z < depth u := by
    simp only [F,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(sg.ends h.1).2.1,h⟩⟩
  have offF (z : Nat) (p : Desc G depth u z) : z ∉ F := by
    intro m
    have lt := ((inF z).mp m).2
    rcases desc_depth p with rfl | l
    · exact Nat.lt_irrefl _ lt
    exact Nat.lt_asymm lt l
  let W : Zone G := {
    boundary := F
    inside := fun v => decide (¬Desc G depth u v ∧ v ∉ F)
    separate := by
      intro v w hv hw e
      simp only [decide_eq_true_eq] at hv
      by_cases m : w ∈ F
      · exact m
      have p : Desc G depth u w := Classical.byContradiction fun np => by simp [np,m] at hw
      exact (hv.2 ((inF v).mpr (desc_cut g sg hu p hv.1 (sg.symm e)))).elim
    disjoint := fun v m => by simp [m]
    full := none }
  have parent (v : Nat) : SeparatorSwap.parent W v = true ↔ Desc G depth u v := by
    simp only [SeparatorSwap.parent,W,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,decide_eq_true_eq]
    exact ⟨fun hh => Classical.byContradiction fun hn => hh.1 ⟨hn,hh.2⟩,
      fun p => ⟨fun hh => hh.1 p,offF _ p⟩⟩
  refine ⟨u,W,adj,(parent u).mpr .root,fun y hy => desc_in g hu ((parent y).mp hy),?_,?_⟩
  · intro y e hy
    have p := (parent y).mp hy
    exact (desc_depth p).resolve_right (Nat.not_lt_of_le (last y (sg.ends e).2.1
      ⟨desc_in g hu p,e⟩))
  · intro y z e hy hz
    obtain ⟨uz,lt⟩ := desc_cut g sg hu ((parent y).mp hy)
      (fun p => Bool.eq_false_iff.mp hz ((parent z).mpr p)) e
    refine ⟨uz,?_⟩
    by_cases eq : z = t
    · exact .inl eq
    exact .inr (g.clique u (sub g hu) t z (sg.symm adj) uz
      (g.earlier u (sub g hu) t mt) lt (Ne.symm eq))

private structure Adjusted (Z : I → Zone G) (J : Branches B) (child : B → I)
    (s : Bits B) (x : Nat) (c d : Coloring n) : Prop where
  proper : Proper G d
  fixed : ∀ u, mask Z J child s u = false → d u = c u
  missing : ∀ u, mask Z J child s u = true → (d u).val ≠ x

private theorem adjust (sg : Simple G) (p : Proper G c)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    (absent : ∀ u ∈ M, c u ≠ h) (s : Bits B) {x : Nat} (hx : x ≠ h.val) :
    Adjusted Z J child s x c (replace c (mask Z J child s) x h) := by
  refine ⟨proper_replace sg p ?_ _,fun _ hu => outside hu,fun _ hu => omitted hu hx.symm⟩
  intro u v hu e
  cases hv : mask Z J child s v
  · exact absent v (separate g hu hv e)
  obtain ⟨_,m,_⟩ := selected g hv
  exact free _ (sub g m)

private theorem finish_two (sg : Simple G) (good : goodOn G c (Z i).boundary)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    (absent : ∀ u ∈ M, c u ≠ h) {s : Bits B} {x y : Nat}
    (hx : x ∈ M.map fun t => (c t).val) (hy : y ∈ M.map fun t => (c t).val)
    (a : Adjusted Z J child s x c d)
    (safe : ∀ v ∈ M, change (row G d v) h.val y
      (dot J.ids (fun j => region G c (Z (child j)).inside v y) (other s)) ≠ zero) :
    Nonempty (Step Z rank i c) := by
  obtain ⟨t,mt,et⟩ := List.mem_map.mp hx
  obtain ⟨w,mw,ew⟩ := List.mem_map.mp hy
  have rest (u : Nat) (m : mask Z J child (other s) u = true) : d u = c u := by
    obtain ⟨j,hj,hs⟩ := selected g m
    exact a.fixed u ((mem g hj s).trans (by simpa [other] using hs))
  have clear : Clear G d (mask Z J child (other s)) h := by
    intro u v hu edge
    cases hv : mask Z J child (other s) v
    · have m := separate g hu hv edge
      rw [a.fixed v (out g ((Z i).disjoint _ (g.retained m)) s)]
      exact absent _ m
    obtain ⟨j,m,_⟩ := selected g hv
    rw [rest _ hv]
    exact free _ (sub g m)
  refine finish g sg good (proper_replace sg a.proper clear y) ?_ ?_ ?_
  · intro u hu
    exact (outside (out g hu _)).trans (a.fixed u (out g hu _))
  · intro v hv
    have eq : region G d (mask Z J child (other s)) v y =
        region G c (mask Z J child (other s)) v y := by
      unfold region
      congr 1
      funext u
      cases hu : mask Z J child (other s) u
      · simp
      rw [rest u hu]
    apply odd_iff.mpr
    rw [replacement_row,eq]
    unfold mask
    rw [sum_mask]
    exact safe v hv
  · intro j
    cases hsj : s j
    · refine ⟨w,mw,?_⟩
      intro u m he
      have sel := (mem g m (other s)).trans (by simp [other,hsj] : other s j = true)
      exact omitted sel (fun hh => absent w mw (Fin.ext (ew.trans hh.symm)))
        ((congrArg Fin.val he).trans ew)
    · refine ⟨t,mt,?_⟩
      intro u m he
      have sel := (mem g m (other s)).trans (by simp [other,hsj] : other s j = false)
      rw [outside sel] at he
      exact a.missing u ((mem g m s).trans hsj) ((congrArg Fin.val he).trans et)

/-- The selected replacement at t has already taken place. Swap on the
descendants of a last neighbour of t. At least the row of t changes. -/
private theorem perturb (sg : Simple G) (p : Proper G c)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    (absent : ∀ u ∈ M, c u ≠ h) {s : Bits B} (hs : FaceSplit.Proper s)
    {t : Nat} (mt : t ∈ M) :
    let e := replace c (mask Z J child s) (c t).val h
    ∃ (d : Coloring n) (x : Fin n) (affected : Nat → Bool), x ≠ h ∧
      Adjusted Z J child s (c t).val c d ∧ affected t = true ∧
      ∀ v, row G d v = change (row G e v) h.val x.val (affected v) := by
  intro e
  have a := adjust g sg p free absent s (x := (c t).val)
    (fun eq => absent t mt (Fin.ext eq))
  obtain ⟨j,js⟩ := hs.1
  obtain ⟨u,W,tu,pu,inside,unique,cut⟩ := deepest g sg j mt
  have desc (y : Nat) (hy : SeparatorSwap.parent W y = true) :
      mask Z J child s y = true := (mem g (inside y hy) s).trans js
  have eu : e u = c u := by
    simp [e,replace,Fin.val_inj,Ne.symm (p tu)]
  have ne : e u ≠ h := by rw [eu]; exact free _ (sub g (inside _ pu))
  have exit : Exit G e (SeparatorSwap.parent W) u h := by
    refine ⟨pu,?_⟩
    intro y z edge py pz
    obtain ⟨uz,tz⟩ := cut y z edge py pz
    refine ⟨?_,fun _ => (a.proper uz).symm⟩
    cases m : mask Z J child s z
    · rw [show e z = c z from a.fixed z m]
      exact absent _ (separate g (desc _ py) m edge)
    · have zt : z ≠ t := by
        intro eq
        subst z
        simp [out g ((Z i).disjoint t (g.retained mt))] at m
      have orig : c z ≠ c t := (p (tz.resolve_left zt)).symm
      obtain ⟨_,hz,_⟩ := selected g m
      simpa [e,replace,Fin.val_inj,orig] using free _ (sub g hz)
  let affected := fun v => region G e (SeparatorSwap.parent W) v (e u).val ^^
    region G e (SeparatorSwap.parent W) v h.val
  refine ⟨SeparatorSwap.temporary W e (e u) h,e u,affected,ne,
    ⟨exit.proper sg a.proper,?_,?_⟩,?_,fun v => SeparatorSwap.temporary_row W e (e u) h v⟩
  · intro v mv
    have off := Bool.eq_false_iff.mpr (fun hv => Bool.eq_false_iff.mp mv (desc v hv))
    simp [SeparatorSwap.temporary,swapped,off,show e v = c v from a.fixed v mv]
  · intro v mv he
    have away : c t ≠ e u := by rw [eu]; exact p tu
    exact a.missing v mv (congrArg Fin.val ((swapped_away away (absent t mt) v).mp (Fin.ext he)))
  · have flip := SeparatorSwap.single_flip (c := e) (x := e u) sg W ne tu pu unique (.inl rfl)
    rw [SeparatorSwap.temporary_row] at flip
    change change (row G e t) h.val (e u).val (affected t) h.val = _ at flip
    cases bit : affected t
    · rw [bit] at flip
      cases q : row G e t h.val <;> simp [change,q] at flip
    · rfl

omit g in
private theorem marked_bit {r : Row} {x h m : Nat} {b : Bool} (ne : m ≠ h) :
    change r h x b m = (r m ^^ (if m = x then b else false)) := by
  cases b <;> simp [change,pair,ne]

omit g in
private theorem h_bit {r : Row} {x h : Nat} {b : Bool} (ne : x ≠ h) :
    change r h x b h = (r h ^^ b) := by
  cases b <;> simp [change, pair, Ne.symm ne]

abbrev Seat (M : List Nat) := {v : Nat // v ∈ M}

omit g in
private theorem mark_eq {π f : Nat → Nat} {X : List Nat} (m : Matching M X π f)
    (u v : Seat M) : π u = π v ↔ u = v :=
  ⟨fun e => Subtype.ext (m.injective u.property v.property e),fun e => by rw [e]⟩

omit g in
private theorem encode {π f : Nat → Nat} {X : List Nat} (m : Matching M X π f)
    (x : Nat) : ∃ y : Option (Seat M), ∀ v : Seat M, π v = x ↔ y = some v := by
  by_cases hit : ∃ u : Seat M, π u = x
  · obtain ⟨u,rfl⟩ := hit
    exact ⟨some u, fun v => by simp only [mark_eq m v u, Option.some.injEq,eq_comm]⟩
  exact ⟨none,fun v => ⟨fun e => (hit ⟨v,e⟩).elim, by simp⟩⟩

/-- The marked coordinate of each row indexes a column of the actual
branch table. A diagonal entry sums to one by the blocking lemma. -/
def counts (Z : I → Zone G) (child : B → I) (M : List Nat) (c : Coloring n)
    (π : Nat → Nat) : FaceSplit.Table (Seat M) B :=
  fun v w j => region G c (Z (child j)).inside v (π w)

private theorem blocked (sg : Simple G) (p : Proper G c)
    (good : goodOn G c (Z i).boundary)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    (absent : ∀ u ∈ M, c u ≠ h)
    (failed : ∀ t ∈ M, ∃ v ∈ M, ¬OddAt G (replace c (Z i).inside (c t).val h) v) :
    Nonempty (Step Z rank i c) := by
  classical
  obtain ⟨π,f,m,old⟩ := blocked_clique g.face p absent
    (fun v hv => good v (g.retained hv)) failed
  let R := counts Z child M c π
  have coords (v w : Seat M) (s : Bits B) :
      region G c (mask Z J child s) v (π w) = dot J.ids (R v w) s :=
    sum_mask Z J.ids child s c _ _
  have odd (v : Seat M) : dot J.ids (R v v) on = true := by
    rw [← coords,all_mask g]
    exact (old _ v.property).2.2
  have ne (v : Seat M) : π v ≠ h.val := by
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp (m.image _ v.property)
    exact fun hh => absent _ mt (Fin.ext (eq.trans hh))
  obtain ⟨r,mr⟩ := g.inhabited
  let a₀ : Seat M := ⟨r,mr⟩
  letI : Nonempty (Seat M) := ⟨a₀⟩
  rcases FaceSplit.face_split J R odd with safe | ⟨s,hs,even,_,repair⟩
  · obtain ⟨s,_,a,b,_,safe⟩ := safe
    apply finish_two g sg good free absent (m.image _ a.property) (m.image _ b.property)
      (adjust g sg p free absent s (ne a))
    intro v mv
    let z : Seat M := ⟨v,mv⟩
    obtain ⟨w,hw⟩ := safe z
    apply witnessed (x := π w)
    change change (row G (replace c (mask Z J child s) (π a) h) z) h.val (π b)
      (dot J.ids (R z b) (other s)) (π w) = true
    rw [replacement_row,coords, (old _ z.property).2.1,marked_bit (ne w),marked_bit (ne w)]
    simpa only [FaceSplit.afterTwo, pair, ne w, decide_false, Bool.false_xor, mark_eq m w z,
      mark_eq m w a, mark_eq m w b, eq_comm (a := w) (b := z)] using hw
  · obtain ⟨t,mt,eq⟩ := List.mem_map.mp (m.image _ a₀.property)
    obtain ⟨d,x,affected,nx,ad,hit,rows⟩ := perturb g sg p free absent hs mt
    obtain ⟨y,hy⟩ := encode m x.val
    obtain ⟨b,safe⟩ := repair (fun v => affected v) y ⟨⟨t,mt⟩,hit⟩
    apply finish_two g sg good free absent (List.mem_map.mpr ⟨t,mt,rfl⟩)
      (m.image _ b.property) ad
    intro v mv
    let z : Seat M := ⟨v,mv⟩
    have init : row G d z = change (pair h.val (π z)) h.val x.val (affected z) := by
      rw [rows,replacement_row,eq,coords,even,(old _ z.property).2.1]
      rfl
    change change (row G d z) h.val (π b) (dot J.ids (R z b) (other s)) ≠ zero
    rw [init]
    rcases safe z with keep | keep
    · apply witnessed (x := h.val)
      rw [h_bit (ne b),h_bit (fun e => nx (Fin.ext e)),pair_first (Ne.symm (ne z))]
      exact keep
    · apply witnessed (x := π z)
      rw [marked_bit (ne z),marked_bit (ne z),pair_last (ne z)]
      simp only [hy z,mark_eq m z b]
      exact keep

/-- Full intersection at a face. No parity table, veto permutation,
choice of child order or auxiliary colouring is an input. -/
theorem step (sg : Simple G) (ready : Ready (Z i) c) : Nonempty (Step Z rank i c) := by
  obtain ⟨p,good,h,free,_⟩ := ready
  have front : goodOn G c M := fun v hv => good v (g.retained hv)
  by_cases present : ∃ t ∈ M, c t = h
  · obtain ⟨t,mt,eq⟩ := present
    exact finish g sg good p (fun _ _ => rfl) front
      (fun _ => ⟨t,mt,fun u hu he => free u (sub g hu) (he.trans eq)⟩)
  have absent : ∀ t ∈ M, c t ≠ h := fun t mt e => present ⟨t,mt,e⟩
  by_cases ok : ∃ t ∈ M, goodOn G (replace c (Z i).inside (c t).val h) M
  · obtain ⟨t,mt,valid⟩ := ok
    have a := adjust g sg p free absent on (x := (c t).val)
      (fun eq => absent t mt (Fin.ext eq))
    rw [← all_mask g] at valid
    exact finish g sg good a.proper (fun u hu => a.fixed u (out g hu on)) valid
      (fun _ => ⟨t,mt,fun u hu he => a.missing u (by rw [all_mask g]; exact sub g hu)
        (congrArg Fin.val he)⟩)
  apply blocked g sg p good free absent
  intro t mt
  exact Classical.byContradiction fun none => ok ⟨t,mt,fun v mv =>
    Classical.byContradiction fun bad => none ⟨v,mv,bad⟩⟩

end KTreeGraph.FaceStep
