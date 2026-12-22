import Graph

/-!
R286 §1, bag-face incidence. Nodes are extensional sets of vertices, so
a reordering of one clique cannot create another incidence node.
-/

namespace KTreeGraph.Incidence

abbrev Node := Nat → Prop
def node (s : List Nat) : Node := fun x => x ∈ s
def omitOne (s : List Nat) (x : Nat) : Node := node (s.erase x)
def incl (a b : Node) : Prop := ∀ ⦃x⦄, a x → b x

variable {k v x : Nat} {s t u : List Nat} {G : Graph} {B F N : List Node}
  {a b f p : Node}

theorem incl_trans {c : Node} (ab : incl a b) (bc : incl b c) : incl a c :=
  fun _ h => bc (ab h)

theorem same_size (nd : s.Nodup) (size : s.length = t.length) (sub : s ⊆ t) :
    node s = node t := by
  funext y
  apply propext
  refine ⟨fun h => sub h, ?_⟩
  intro yt
  apply Classical.byContradiction
  intro no
  have extra : (y :: s).Nodup := List.nodup_cons.mpr ⟨no, nd⟩
  have in_t : y :: s ⊆ t := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact yt
    exact sub m
  have le := extra.length_le_of_subset in_t
  rw [List.length_cons, size] at le
  omega

theorem codim_one (nd : s.Nodup) (nt : t.Nodup) (size : s.length = t.length + 1)
    (sub : t ⊆ s) : ∃ x ∈ s, node t = omitOne s x := by
  have miss : ∃ x ∈ s, x ∉ t := by
    apply Classical.byContradiction
    intro no
    have rev : s ⊆ t := fun y hy => Classical.byContradiction (fun e => no ⟨y, hy, e⟩)
    have le := nd.length_le_of_subset rev
    omega
  obtain ⟨y, my, no⟩ := miss
  refine ⟨y, my, same_size nt ?_ ?_⟩
  · rw [List.length_erase_of_mem my, size]
    omega
  intro z hz
  exact nd.mem_erase_iff.mpr ⟨fun e => no (e ▸ hz), sub hz⟩

theorem distinct_faces (nd : s.Nodup) (nt : t.Nodup) (sub : t ⊆ s) :
    (t.map (omitOne s)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nt
  intro x y hx _ ne eq
  have kept : omitOne s y x := nd.mem_erase_iff.mpr ⟨ne, sub hx⟩
  rw [← eq] at kept
  exact (nd.mem_erase_iff.mp kept).1 rfl

def Realized (G : Graph) (n : Nat) (a : Node) : Prop :=
  ∃ s, Clique G s ∧ s.length = n ∧ a = node s

theorem Realized.inside {n : Nat} (ha : Realized G n a) (hx : a x) : x ∈ G.verts := by
  obtain ⟨l, q, _, rfl⟩ := ha
  exact q.subset hx

theorem Realized.lift {n : Nat} (ha : Realized G n a) : Realized (attach G v t) n a := by
  obtain ⟨l, q, sz, eq⟩ := ha
  exact ⟨l, ⟨q.nodup, fun _ h => .tail _ (q.subset h),
    fun _ _ hx hy ne => attach_adj.mpr (.inl (q.pair hx hy ne))⟩, sz, eq⟩

theorem erase_realized (q : Clique G s) (size : s.length = k+1) (hx : x ∈ s) :
    Realized G k (omitOne s x) := by
  refine ⟨s.erase x, ⟨q.nodup.erase x, fun _ m => q.subset (List.mem_of_mem_erase m),
    fun _ _ h i ne => q.pair (List.mem_of_mem_erase h) (List.mem_of_mem_erase i) ne⟩,
    ?_, rfl⟩
  rw [List.length_erase_of_mem hx, size]
  omega

theorem new_bag (fresh : v ∉ G.verts) (q : Clique G s) :
    Clique (attach G v s) (v :: s) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => fresh (q.subset h), q.nodup⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .head _
    exact .tail _ (q.subset hx)
  intro x y hx hy ne
  apply attach_adj.mpr
  rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
  · exact (ne (ex.trans ey.symm)).elim
  · exact .inr (.inl ⟨ex, my⟩)
  · exact .inr (.inr ⟨ey, mx⟩)
  exact .inl (q.pair mx my ne)

/-- Every actual clique is either an old clique or is in the new bag.
If it contains the fresh vertex it must be in the new bag. -/
theorem clique_split (tree : KTree k G) (fresh : v ∉ G.verts) (q : Clique G s)
    (c : Clique (attach G v s) t) :
    Clique G t ∨ (v ∈ t ∧ t ⊆ v :: s) := by
  by_cases m : v ∈ t
  · right
    refine ⟨m, ?_⟩
    intro z hz
    by_cases e : z = v
    · exact List.mem_cons.mpr (.inl e)
    exact .tail _ ((tree.new_neighbors fresh q z).mp (c.pair m hz (Ne.symm e)))
  left
  have ne (z : Nat) (hz : z ∈ t) : z ≠ v := fun eq => m (eq ▸ hz)
  refine ⟨c.nodup, fun z hz => (List.mem_cons.mp (c.subset hz)).resolve_left (ne z hz), ?_⟩
  intro y z hy hz diff
  rcases attach_adj.mp (c.pair hy hz diff) with h | h | h
  · exact h
  · exact (ne _ hy h.1).elim
  exact (ne _ hz h.1).elim

/-- A generative description of the actual inclusion incidence graph.
The only edges introduced in a step are the single edge from the new bag
to its parent face and the k edges to its new leaf faces. The join field
is the local running-intersection property. -/
inductive Growth (k : Nat) : List Node → List Node → Prop
  | star {b : Node} {F : List Node} (nd : F.Nodup) (size : F.length = k+1)
      (all : ∀ f ∈ F, incl f b) : Growth k [b] F
  | step {B F N : List Node} {p b : Node}
      (prev : Growth k B F) (parent : p ∈ F) (fresh : b ∉ B)
      (nd : N.Nodup) (size : N.length = k) (new : ∀ f ∈ N, f ∉ F)
      (old : ∀ f ∈ F, incl f b ↔ f = p)
      (leaves : ∀ f ∈ N, incl f b)
      (separate : ∀ f ∈ N, ∀ a ∈ B, ¬ incl f a)
      (join : ∀ a ∈ B, ∀ x, a x → b x → p x) :
      Growth k (b :: B) (N ++ F)

theorem Growth.counts (g : Growth k B F) :
    B.Nodup ∧ F.Nodup ∧ F.length = B.length * k + 1 := by
  induction g with
  | star nd size _ => exact ⟨by simp, nd, by simp [size]⟩
  | step _ _ fresh nd size new _ _ _ _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨fresh, ih.1⟩, ?_, ?_⟩
    · exact List.pairwise_append.mpr ⟨nd, ih.2.1,
        fun _ hf _ hg e => new _ hf (e.symm ▸ hg)⟩
    rw [List.length_append, List.length_cons, size, ih.2.2, Nat.add_mul, Nat.one_mul]
    omega

structure Atlas (k : Nat) (G : Graph) (B F : List Node) : Prop where
  growth : Growth k B F
  size : B.length + k = G.verts.length
  bags : ∀ b ∈ B, Realized G (k+1) b
  faces : ∀ f ∈ F, Realized G k f
  cover : ∀ t, Clique G t → ∃ b ∈ B, incl (node t) b
  all_faces : ∀ t, Clique G t → t.length = k → node t ∈ F


namespace Atlas

theorem initial (nd : s.Nodup) (size : s.length = k+1) :
    Atlas k (complete s) [node s] (s.map (omitOne s)) := by
  have cl := complete_clique nd
  refine ⟨.star (distinct_faces nd nd (fun _ h => h)) (by simp [size]) ?_,
    by change 1 + k = s.length; omega, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    exact fun _ h => List.mem_of_mem_erase h
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨s, cl, size, rfl⟩
  · intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact erase_realized cl size hx
  · intro t ct
    exact ⟨_, .head _, fun _ h => ct.subset h⟩
  intro t ct sz
  obtain ⟨x, hx, eq⟩ := codim_one nd ct.nodup (size.trans (congrArg Nat.succ sz.symm)) ct.subset
  exact List.mem_map.mpr ⟨x, hx, eq.symm⟩

/-- Every (k+1)-clique occurs, since coverage and equal cardinalities
identify it with its covering bag. -/
theorem all_bags (A : Atlas k G B F) (ct : Clique G t) (size : t.length = k+1) :
    node t ∈ B := by
  obtain ⟨b, hb, sub⟩ := A.cover t ct
  obtain ⟨l, _, sz, rfl⟩ := A.bags b hb
  have eq : node t = node l := same_size ct.nodup (size.trans sz.symm) (fun _ h => sub h)
  exact eq.symm ▸ hb

theorem disjoint (A : Atlas k G B F) (hb : b ∈ B) (hf : b ∈ F) : False := by
  obtain ⟨s, cs, sz, rfl⟩ := A.bags _ hb
  obtain ⟨t, _, tz, eq⟩ := A.faces _ hf
  have sub : s ⊆ t := fun y h => (show node t y from eq ▸ (show node s y from h))
  have le := cs.nodup.length_le_of_subset sub
  omega

/-- The parent is the only old k-face contained in the arriving bag.
No identity of vertex-list order is assumed. -/
theorem parent_iff (A : Atlas k G B F) (fresh : v ∉ G.verts) (size : s.length = k)
    (hf : f ∈ F) : incl f (node (v :: s)) ↔ f = node s := by
  constructor
  · intro sub
    obtain ⟨l, cl, sz, rfl⟩ := A.faces _ hf
    apply same_size cl.nodup (sz.trans size.symm)
    intro x hx
    exact (List.mem_cons.mp (sub hx)).resolve_left (fun e => fresh (e ▸ cl.subset hx))
  intro eq
  subst f
  exact fun _ hx => .tail _ hx

theorem grow (A : Atlas k G B F) (tree : KTree k G) (fresh : v ∉ G.verts)
    (q : Clique G s) (size : s.length = k) :
    Atlas k (attach G v s) (node (v :: s) :: B) (s.map (omitOne (v :: s)) ++ F) := by
  have bag := new_bag fresh q
  have len : (v :: s).length = k+1 := by simp [size]
  have no : v ∉ s := fun h => fresh (q.subset h)
  have contains (f : Node) (hf : f ∈ s.map (omitOne (v :: s))) : f v := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact bag.nodup.mem_erase_iff.mpr ⟨fun e => no (e.symm ▸ hx), .head _⟩
  have none : node (v :: s) ∉ B :=
    fun h => fresh ((A.bags _ h).inside (show node (v :: s) v from .head _))
  have sep (f : Node) (hf : f ∈ s.map (omitOne (v :: s))) :
      f ∉ F := fun h => fresh ((A.faces _ h).inside (contains f hf))
  refine ⟨.step A.growth (A.all_faces s q size) none
    (distinct_faces bag.nodup q.nodup (fun _ h => .tail _ h)) (by simp [size]) sep
    (fun _ hf => A.parent_iff fresh size hf) ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    exact fun _ h => List.mem_of_mem_erase h
  · intro f hf a ha sub
    exact fresh ((A.bags _ ha).inside (sub (contains f hf)))
  · intro a ha x hx m
    exact (List.mem_cons.mp m).resolve_left (fun e => fresh (e ▸ (A.bags _ ha).inside hx))
  · change B.length + 1 + k = G.verts.length + 1
    have sz := A.size
    omega
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | old
    · exact ⟨_, bag, len, rfl⟩
    exact (A.bags _ old).lift
  · intro f hf
    rcases List.mem_append.mp hf with new | old
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp new
      exact erase_realized bag len (.tail _ hx)
    exact (A.faces _ old).lift
  · intro t ct
    rcases clique_split tree fresh q ct with prev | ⟨_, sub⟩
    · obtain ⟨a, ha, inc⟩ := A.cover _ prev
      exact ⟨a, .tail _ ha, inc⟩
    exact ⟨_, .head _, fun _ h => sub h⟩
  intro t ct sz
  apply List.mem_append.mpr
  rcases clique_split tree fresh q ct with prev | ⟨vt, sub⟩
  · exact .inr (A.all_faces _ prev sz)
  obtain ⟨x, hx, eq⟩ := codim_one bag.nodup ct.nodup (len.trans (congrArg Nat.succ sz.symm)) sub
  have keeps : omitOne (v :: s) x v := eq ▸ (show node t v from vt)
  have vx := (bag.nodup.mem_erase_iff.mp keeps).1
  exact .inl (List.mem_map.mpr ⟨x, (List.mem_cons.mp hx).resolve_left vx.symm, eq.symm⟩)

end Atlas

theorem exists_atlas (tree : KTree k G) : ∃ B F, Atlas k G B F := by
  induction tree with
  | base nd sz => exact ⟨_, _, Atlas.initial nd sz⟩
  | step prev fresh q sz ih =>
    obtain ⟨_, _, A⟩ := ih
    exact ⟨_, _, A.grow prev fresh q sz⟩


/-- A walk in the bipartite inclusion graph, with every visited node
containing X. Taking X empty gives unrestricted connectivity. -/
inductive Walk (B F : List Node) (X : Node) : Node → Node → Prop
  | stay {a : Node} (bag : a ∈ B) (keep : incl X a) : Walk B F X a a
  | edge {f b : Node} (face : f ∈ F) (bag : b ∈ B) (inc : incl f b) (keep : incl X f) :
      Walk B F X f b
  | symm {a b : Node} (w : Walk B F X a b) : Walk B F X b a
  | trans {a b c : Node} (u : Walk B F X a b) (v : Walk B F X b c) : Walk B F X a c

variable {X : Node} {c : Node}

theorem Walk.lift (w : Walk B F X a b) : Walk (c :: B) (N ++ F) X a b := by
  induction w with
  | stay mem inc => exact .stay (.tail _ mem) inc
  | edge hf hb sub keep =>
    exact .edge (List.mem_append.mpr (.inr hf)) (.tail _ hb) sub keep
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Growth.face_in_bag (g : Growth k B F) :
    ∀ f ∈ F, ∃ a ∈ B, incl f a := by
  induction g with
  | star _ _ all => exact fun f hf => ⟨_, .head _, all f hf⟩
  | step _ _ _ _ _ _ _ leaves _ _ ih =>
    intro f hf
    rcases List.mem_append.mp hf with new | old
    · exact ⟨_, .head _, leaves _ new⟩
    obtain ⟨a, ha, sub⟩ := ih f old
    exact ⟨a, .tail _ ha, sub⟩

theorem Growth.bag_walk (g : Growth k B F) (X : Node) :
    ∀ a ∈ B, ∀ c ∈ B, incl X a → incl X c → Walk B F X a c := by
  induction g with
  | star _ _ _ =>
    intro a ha c hc keep _
    have eq := (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hc).symm
    subst c
    exact .stay ha keep
  | @step B F N p b prev parent _ _ _ _ old _ _ join ih =>
    have go (y : Node) (hy : y ∈ B) (xb : incl X b) (xy : incl X y) :
        Walk (b :: B) (N ++ F) X b y := by
      have xp : incl X p := fun x hx => join y hy x (xy hx) (xb hx)
      obtain ⟨a, ha, pa⟩ := prev.face_in_bag _ parent
      have pb := (old _ parent).mpr rfl
      have start : Walk (b :: B) (N ++ F) X p b :=
        .edge (List.mem_append.mpr (.inr parent)) (.head _) pb xp
      have enter : Walk B F X p a := .edge parent ha pa xp
      exact start.symm.trans ((enter.trans (ih a ha y hy (incl_trans xp pa) xy)).lift)
    intro a ha c hc xa xc
    rcases List.mem_cons.mp ha with ab | ma <;> rcases List.mem_cons.mp hc with cb | mc
    · subst a c
      exact .stay (.head _) xa
    · subst a
      exact go _ mc xa xc
    · subst c
      exact (go _ ma xc xa).symm
    exact (ih _ ma _ mc xa xc).lift

/-- Running intersection for arbitrary vertex sets, including a singleton
and the empty set. This includes face endpoints as well as bag endpoints. -/
theorem Growth.connected (g : Growth k B F) (ha : a ∈ B ∨ a ∈ F) (hb : b ∈ B ∨ b ∈ F)
    (xa : incl X a) (xb : incl X b) : Walk B F X a b := by
  have entry (y : Node) (hy : y ∈ B ∨ y ∈ F) (xy : incl X y) :
      ∃ z ∈ B, incl X z ∧ Walk B F X y z := by
    rcases hy with bag | face
    · exact ⟨y, bag, xy, .stay bag xy⟩
    obtain ⟨z, hz, sub⟩ := g.face_in_bag y face
    exact ⟨z, hz, incl_trans xy sub, .edge face hz sub xy⟩
  obtain ⟨u, hu, xu, au⟩ := entry a ha xa
  obtain ⟨v, hv, xv, bv⟩ := entry b hb xb
  exact au.trans ((g.bag_walk X _ hu _ hv xu xv).trans bv.symm)

theorem Atlas.vertex_walk (A : Atlas k G B F) (ha : a ∈ B ∨ a ∈ F) (hb : b ∈ B ∨ b ∈ F)
    (ax : a x) (bx : b x) : Walk B F (fun y => y = x) a b :=
  A.growth.connected ha hb (fun _ e => e.symm ▸ ax) (fun _ e => e.symm ▸ bx)

theorem Atlas.connected (A : Atlas k G B F) (ha : a ∈ B ∨ a ∈ F) (hb : b ∈ B ∨ b ∈ F) :
    Walk B F (fun _ => False) a b :=
  A.growth.connected ha hb (fun _ h => h.elim) (fun _ h => h.elim)

/-- Exact degree at any bag in the unpruned incidence graph. -/
theorem Atlas.incident_faces (A : Atlas k G B F) (hb : b ∈ B) :
    ∃ L : List Node, L.Nodup ∧ L.length = k+1 ∧ ∀ f, f ∈ L ↔ f ∈ F ∧ incl f b := by
  obtain ⟨s, q, size, rfl⟩ := A.bags b hb
  refine ⟨s.map (omitOne s), distinct_faces q.nodup q.nodup (fun _ m => m),
    by simp [size], ?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    obtain ⟨l, cl, sz, eq⟩ := erase_realized q size hx
    exact ⟨eq.symm ▸ A.all_faces l cl sz, fun _ h => List.mem_of_mem_erase h⟩
  rintro ⟨hf, inclf⟩
  obtain ⟨t, ct, sz, rfl⟩ := A.faces _ hf
  obtain ⟨x, hx, eq⟩ := codim_one q.nodup ct.nodup (size.trans (congrArg Nat.succ sz.symm))
    (fun _ h => inclf h)
  exact List.mem_map.mpr ⟨x, hx, eq.symm⟩

theorem Growth.euler (g : Growth k B F) : B.length * (k+1) + 1 = B.length + F.length := by
  rw [g.counts.2.2, Nat.mul_add, Nat.mul_one]
  omega


/-- A separating cut for an incidence. Every edge other than (f,b)
has both ends on the same side, so (f,b) lies on no cycle. -/
def Cut (B F : List Node) (f b : Node) : Prop :=
  ∃ side : Node → Prop, side f ∧ ¬ side b ∧
    ∀ u ∈ F, ∀ y ∈ B, incl u y → (u ≠ f ∨ y ≠ b) → (side u ↔ side y)

private theorem leaf_cut (sep : ∀ y ∈ B, y ∉ F) (hf : f ∈ F)
    (only : ∀ y ∈ B, incl f y → y = b) (hb : b ∈ B) : Cut B F f b := by
  refine ⟨fun y => y = f, rfl, fun e => sep b hb (e.symm ▸ hf), ?_⟩
  intro u _ y hy sub diff
  constructor
  · intro uf
    subst u
    exact (diff.elim (fun h => h rfl) (fun h => h (only y hy sub))).elim
  intro yf
  exact (sep y hy (yf.symm ▸ hf)).elim

theorem Growth.bridge (g : Growth k B F) (sep : ∀ y ∈ B, y ∉ F) :
    ∀ f ∈ F, ∀ a ∈ B, incl f a → Cut B F f a := by
  classical
  induction g with
  | star _ _ _ =>
    intro f hf a ha _
    exact leaf_cut sep hf (fun _ hy _ =>
      (List.mem_singleton.mp hy).trans (List.mem_singleton.mp ha).symm) ha
  | @step B F N p b _ parent fresh _ _ new old _ separate _ ih =>
    have prevSep (y : Node) (hy : y ∈ B) (h : y ∈ F) :=
      sep y (.tail _ hy) (List.mem_append.mpr (.inr h))
    have oldF (u : Node) (hu : u ∈ F) : ¬ (u = b ∨ u ∈ N) := by
      rintro (rfl | hn)
      · exact sep _ (.head _) (List.mem_append.mpr (.inr hu))
      exact new _ hn hu
    have oldB (y : Node) (hy : y ∈ B) : ¬ (y = b ∨ y ∈ N) := by
      rintro (rfl | hn)
      · exact fresh hy
      exact sep _ (.tail _ hy) (List.mem_append.mpr (.inl hn))
    intro f hf a ha sub
    rcases List.mem_append.mp hf with nf | ofc
    · have only (y : Node) (hy : y ∈ b :: B) (inc : incl f y) : y = b := by
        rcases List.mem_cons.mp hy with eq | oy
        · exact eq
        exact (separate f nf y oy inc).elim
      exact leaf_cut sep (List.mem_append.mpr (.inl nf))
        (fun y hy inc => (only y hy inc).trans (only a ha sub).symm) ha
    rcases List.mem_cons.mp ha with eq | oa
    · subst a
      have fp := (old _ ofc).mp sub
      subst f
      refine ⟨fun u => ¬ (u = b ∨ u ∈ N), oldF _ parent, fun no => no (.inl rfl), ?_⟩
      intro u hu y hy inc diff
      rcases List.mem_append.mp hu with nu | ou <;> rcases List.mem_cons.mp hy with eq | oy
      · subst y
        exact iff_of_false (fun no => no (.inr nu)) (fun no => no (.inl rfl))
      · exact (separate u nu y oy inc).elim
      · subst y
        exact (diff.elim (fun no => no ((old u ou).mp inc)) (fun no => no rfl)).elim
      exact iff_of_true (oldF u ou) (oldB y oy)
    obtain ⟨side, yes, no, cut⟩ := ih prevSep f ofc a oa sub
    refine ⟨fun u => if u = b ∨ u ∈ N then side p else side u, ?_, ?_, ?_⟩
    · simpa only [if_neg (oldF f ofc)] using yes
    · simpa only [if_neg (oldB a oa)] using no
    intro u hu y hy inc diff
    rcases List.mem_append.mp hu with nu | ou <;> rcases List.mem_cons.mp hy with eq | oy
    · subst y
      simp [nu]
    · exact (separate u nu y oy inc).elim
    · subst y
      have up := (old u ou).mp inc
      subst u
      simp
    simpa only [if_neg (oldF u ou), if_neg (oldB y oy)] using cut u ou y oy inc diff

theorem Atlas.bridge (A : Atlas k G B F) (hf : f ∈ F) (hb : b ∈ B) (inc : incl f b) :
    Cut B F f b := A.growth.bridge (fun _ m n => A.disjoint m n) f hf b hb inc


theorem Atlas.edge_in_bag (A : Atlas k G B F) (tree : KTree k G) {y : Nat}
    (xy : G.Adj x y) : ∃ b ∈ B, b x ∧ b y := by
  obtain ⟨hx, hy, ne⟩ := tree.simple.ends xy
  have q : Clique G [x, y] := by
    refine ⟨by simp [ne], ?_, ?_⟩
    · intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact hx
      exact hy
    intro u v hu hv uv
    simp at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (uv rfl).elim
    · exact xy
    · exact tree.simple.symm xy
    exact (uv rfl).elim
  obtain ⟨m, hm, sub⟩ := A.cover _ q
  exact ⟨m, hm, sub (.head _), sub (.tail _ (.head _))⟩

/-- A vertex outside the cut face stays on the same side along a walk
through nodes containing it. -/
private theorem Walk.side {u w : Node} (walk : Walk B F (fun z => z = x) u w)
    {side : Node → Prop} (cut : ∀ y ∈ F, ∀ z ∈ B, incl y z →
      (y ≠ f ∨ z ≠ b) → (side y ↔ side z)) (away : ¬ f x) : side u ↔ side w := by
  induction walk with
  | stay => rfl
  | edge hf hb inc keep =>
    exact cut _ hf _ hb inc (.inl (fun e => away (e ▸ keep (show x = x from rfl))))
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- The graph-level separation used in §1. Outside the attachment face,
vertices occurring on opposite sides cannot coincide and have no edge. -/
theorem Atlas.separator (A : Atlas k G B F) (tree : KTree k G)
    (hf : f ∈ F) (hb : b ∈ B) (inc : incl f b) :
    ∃ side : Node → Prop, side f ∧ ¬ side b ∧
      ∀ u w, (u ∈ B ∨ u ∈ F) → (w ∈ B ∨ w ∈ F) → side u → ¬ side w →
        ∀ x y, u x → w y → ¬ f x → ¬ f y → x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨side, left, right, cut⟩ := A.bridge hf hb inc
  refine ⟨side, left, right, ?_⟩
  intro u w hu hw su sw x y ux wy nx ny
  constructor
  · intro eq
    subst y
    exact sw (((A.vertex_walk hu hw ux wy).side cut nx).mp su)
  intro xy
  obtain ⟨d, hd, dx, dy⟩ := A.edge_in_bag tree xy
  have sd := ((A.vertex_walk hu (.inl hd) ux dx).side cut nx).mp su
  exact sw (((A.vertex_walk (.inl hd) hw dy wy).side cut ny).mp sd)

end KTreeGraph.Incidence
