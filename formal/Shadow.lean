import Depth
import Local

/-!
Extending a prescribed recolouring on the closed neighbourhood of a.
On the remaining vertices in R we greedily preserve palette classes.
The order starts at a. In this order a neighbour of a cannot have an
earlier neighbour outside the closed neighbourhood, since its earlier
neighbours span a clique. Thus the boundary need not itself be a clique.
-/
namespace KTreeGraph.Shadow

def star (G : Graph) (a u : Nat) : Prop := u = a ∨ G.Adj a u

def loose (G : Graph) (R : Nat → Bool) (a u : Nat) : Prop :=
  R u = true ∧ ¬star G a u

def Within {n : Nat} (W : Fin n → Prop) (c d : Coloring n) : Prop :=
  ∀ u, d u = c u ∨ (W (c u) ∧ W (d u))

variable {k n a u v : Nat} {G : Graph} {R : Nat → Bool} {W : Fin n → Prop}
  {c d e : Coloring n} {dep : Nat → Nat}

theorem Within.away (m : Within W c d) {x : Fin n} (nx : ¬W x) (u : Nat) :
    d u = x ↔ c u = x := by
  rcases m u with eq | ⟨h,g⟩
  · rw [eq]
  exact ⟨fun eq => (nx (eq ▸ g)).elim,fun eq => (nx (eq ▸ h)).elim⟩

theorem Within.missing (m : Within W c d) {x : Fin n} (nx : ¬W x)
    (absent : ∀ u, R u = true → c u ≠ x) : ∀ u, R u = true → d u ≠ x :=
  fun u hu eq => absent u hu ((m.away nx u).mp eq)

theorem Within.trans (m : Within W c d) (l : Within W d e) : Within W c e := by
  intro u
  rcases l u with eq | ⟨h,g⟩
  · rw [eq]; exact m u
  exact .inr ⟨(m u).elim (fun eq => eq ▸ h) And.left,g⟩

theorem Within.mono {V : Fin n → Prop} (m : Within W c d) (sub : ∀ x, W x → V x) :
    Within V c d := by
  intro u
  exact (m u).imp id fun h => ⟨sub _ h.1, sub _ h.2⟩

/-- An edge from an unprescribed vertex to a prescribed one always
points towards a vertex earlier in the order. -/
theorem inward (sg : Simple G) (o : BirthOrder G [a] dep)
    (boundary : ∀ ⦃u v⦄, loose G R a u → R v = false → G.Adj u v → star G a v)
    (hu : loose G R a u) (hv : ¬loose G R a v) (edge : G.Adj u v) :
    dep v < dep u := by
  have fixed : star G a v := by
    cases h : R v
    · exact boundary hu h edge
    exact Classical.byContradiction fun off => hv ⟨h,off⟩
  rcases fixed with eq | av
  · subst v
    exact (hu.2 (.inr (sg.symm edge))).elim
  have first := o.root v (sg.ends edge).2.1
    (fun m => (sg.ends av).2.2 (List.mem_singleton.mp m).symm) a (.head _)
  apply Nat.lt_of_not_ge
  intro le
  have lt := Nat.lt_of_le_of_ne le (o.strict edge)
  exact hu.2 (.inr (o.earlier (sg.symm av) (sg.symm edge) first lt
    (fun eq => hu.2 (.inl eq.symm))))

/-- A vertex may keep its old colour outside W. If its original colour
is in W, the earlier clique occupies strictly fewer than all of W. -/
private theorem choose (sg : Simple G) (o : BirthOrder G [a] dep)
    (p : Proper G c) (m : Within W c e) (u : Nat) :
    ∃ y, (y = c u ∨ (W (c u) ∧ W y)) ∧ ∀ v, G.Adj u v → dep v < dep u → y ≠ e v := by
  classical
  let F := G.verts.filter fun v => G.edge u v && decide (dep v < dep u)
  have mem (v : Nat) : v ∈ F ↔ G.Adj u v ∧ dep v < dep u := by
    simp only [F,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(sg.ends h.1).2.1,h⟩⟩
  have cl : Clique G F := by
    refine ⟨sg.nodup.filter _,fun _ hv => (List.mem_filter.mp hv).1,?_⟩
    intro v w hv hw ne
    obtain ⟨uv,ltv⟩ := (mem v).mp hv
    obtain ⟨uw,ltw⟩ := (mem w).mp hw
    exact o.earlier uv uw ltv ltw ne
  have free : c u ∉ F.map c := by
    intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    exact p ((mem v).mp hv).1 eq.symm
  let L := (List.finRange n).filter fun x => decide (W x)
  have same (x : Fin n) : x ∈ L ↔ W x := by simp [L,List.mem_finRange]
  have classes (v : Nat) (_ : v ∈ F) : KTreeGraph.LocalRepair.Within L (c v) (e v) := by
    unfold KTreeGraph.LocalRepair.Within
    simp only [same]
    rcases m v with eq | ⟨old,new⟩
    · simp [eq]
    exact ⟨iff_of_true new old,fun no => (no old).elim⟩
  obtain ⟨y,hy,room⟩ := KTreeGraph.LocalRepair.face_room
    ((List.nodup_finRange n).filter _) (cl.colors p) free classes
  refine ⟨y,?_,?_⟩
  · by_cases old : W (c u)
    · exact .inr ⟨old,(same y).mp (hy.1.mpr ((same _).mpr old))⟩
    exact .inl (hy.2 (fun h => old ((same _).mp h)))
  · intro v edge lt eq
    exact room (List.mem_map.mpr ⟨v,(mem v).mpr ⟨edge,lt⟩,eq.symm⟩)

private theorem bound (dep : Nat → Nat) (L : List Nat) :
    ∃ b, ∀ v ∈ L, dep v < b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons u L ih =>
    obtain ⟨b,lt⟩ := ih
    refine ⟨b + dep u + 1,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | m
    · omega
    have := lt v m
    omega

/-- Complete the partial colouring d without disturbing its values
outside R or anywhere on N[a]. Each change relative to c stays in W.
The initial values of d on the loose vertices may in particular equal c. -/
theorem extend (tree : KTree k G) (ma : a ∈ G.verts)
    (boundary : ∀ ⦃u v⦄, loose G R a u → R v = false → G.Adj u v → star G a v)
    (p : Proper G c)
    (part : ∀ ⦃u v⦄, ¬loose G R a u → ¬loose G R a v → G.Adj u v → d u ≠ d v)
    (moves : Within W c d) :
    ∃ e : Coloring n, Proper G e ∧ (∀ u, ¬loose G R a u → e u = d u) ∧ Within W c e := by
  classical
  have root : Clique G [a] := by
    refine ⟨by simp,fun v hv => (List.mem_singleton.mp hv).symm ▸ ma,?_⟩
    intro v w hv hw ne
    exact (ne ((List.mem_singleton.mp hv).trans (List.mem_singleton.mp hw).symm)).elim
  obtain ⟨dep,o⟩ := tree.birth_order root
  let done := fun b u => ¬loose G R a u ∨ dep u < b
  have build (b : Nat) : ∃ e : Coloring n, Within W c e ∧
      (∀ u, ¬loose G R a u → e u = d u) ∧
      ∀ ⦃u v⦄, done b u → done b v → G.Adj u v → e u ≠ e v := by
    induction b with
    | zero =>
      refine ⟨d,moves,fun _ _ => rfl,?_⟩
      intro u v hu hv
      exact part (hu.resolve_right (Nat.not_lt_zero _)) (hv.resolve_right (Nat.not_lt_zero _))
    | succ b ih =>
      obtain ⟨e,m,fix,ok⟩ := ih
      have room := choose tree.simple o p m
      let f := fun u => if done b u then e u else (room u).choose
      have newer (u : Nat) (hu : done (b+1) u) (no : ¬done b u) :
          loose G R a u ∧ dep u = b := by
        have flex : loose G R a u := Classical.byContradiction fun h => no (.inl h)
        have lt := hu.resolve_left (fun h => h flex)
        have ge : ¬dep u < b := fun h => no (.inr h)
        exact ⟨flex, by omega⟩
      have mixed (u v : Nat) (hu : done (b+1) u) (no : ¬done b u) (hv : done b v)
          (edge : G.Adj u v) : f u ≠ f v := by
        obtain ⟨flex,eq⟩ := newer u hu no
        simp only [f,if_neg no,if_pos hv]
        apply (room u).choose_spec.2 v edge
        rcases hv with fixed | lt
        · exact inward tree.simple o boundary flex fixed edge
        rwa [eq]
      refine ⟨f,?_,?_,?_⟩
      · intro u
        unfold f
        split
        · exact m u
        exact (room u).choose_spec.1
      · intro u hu
        exact (if_pos (show done b u from .inl hu)).trans (fix u hu)
      · intro u v hu hv edge
        by_cases pu : done b u
        · by_cases pv : done b v
          · simpa only [f,if_pos pu,if_pos pv] using ok pu pv edge
          exact Ne.symm (mixed v u hv pv pu (tree.simple.symm edge))
        by_cases pv : done b v
        · exact mixed u v hu pu pv edge
        exact (o.strict edge ((newer u hu pu).2.trans (newer v hv pv).2.symm)).elim
  obtain ⟨b,limit⟩ := bound dep G.verts
  obtain ⟨e,m,fix,ok⟩ := build b
  refine ⟨e,?_,fix,m⟩
  intro u v edge
  obtain ⟨hu,hv,_⟩ := tree.simple.ends edge
  exact ok (.inr (limit u hu)) (.inr (limit v hv)) edge

end KTreeGraph.Shadow
