import Solver

/-!
A statement using the addition ordering in Kashima and Ozeki,
arXiv:2504.20573v1, pp. 1-2. The definitions below refer only to a
single adjacency table E on the final vertex set V. Entries outside
V × V may have arbitrary values. Vertex names need not be contiguous.

Read the final theorem with the four definitions at the start. No
internal graph, branch, row, or coloring predicates occur in its type.
-/
namespace KashimaOzeki

abbrev Table := Nat → Nat → Bool

/-- The newest vertex appears first. Every stage uses the same table E. -/
inductive Addition (k : Nat) (E : Table) : List Nat → Prop
  | start {s : List Nat} (distinct : s.Nodup) (size : s.length = k+1)
      (complete : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → E x y = true) : Addition k E s
  | add {v : Nat} {s : List Nat} (prev : Addition k E s) (fresh : v ∉ s)
      (degree : (s.filter (E v)).length = k)
      (clique : ∀ x ∈ s.filter (E v), ∀ y ∈ s.filter (E v), x ≠ y → E x y = true) :
      Addition k E (v :: s)

/-- A finite simple undirected graph with an addition ordering. -/
def Tree (k : Nat) (V : List Nat) (E : Table) : Prop :=
  (∀ x ∈ V, E x x = false) ∧
  (∀ x ∈ V, ∀ y ∈ V, E x y = E y x) ∧
  ∃ s, V.Perm s ∧ Addition k E s

/-- Colors are indexed from zero. Count the neighbors of each color
by filtering the open neighborhood, ignoring isolated vertices. -/
def Valid (V : List Nat) (E : Table) {n : Nat} (c : Nat → Fin n) : Prop :=
    (∀ x ∈ V, ∀ y ∈ V, E x y = true → c x ≠ c y) ∧
    ∀ x ∈ V, (∃ y ∈ V, E x y = true) →
      ∃ i : Fin n, ((V.filter (E x)).filter (fun y => c y == i)).length % 2 = 1

def Admits (V : List Nat) (E : Table) (n : Nat) : Prop := ∃ c : Nat → Fin n, Valid V E c

open KTreeGraph
variable {k n : Nat} {V : List Nat} {E : Table} {G : Graph}

theorem Addition.represent (ord : Addition k E V) (irr : ∀ x ∈ V, E x x = false)
    (sym : ∀ x ∈ V, ∀ y ∈ V, E x y = E y x) :
    ∃ H : Graph, KTree k H ∧ H.verts = V ∧
      ∀ x ∈ V, ∀ y ∈ V, H.edge x y = E x y := by
  induction ord with
  | @start s nd len all =>
    refine ⟨complete s,.base nd len,rfl,?_⟩
    intro x mx y my
    apply Bool.eq_iff_iff.mpr
    change (complete s).Adj x y ↔ _
    rw [complete_adj]
    by_cases e : x = y
    · subst y
      simp [irr x mx]
    simp [mx,my,e,all x mx y my e]
  | @add v s _ fresh len all ih =>
    obtain ⟨H,t,rfl,same⟩ := ih (fun x m => irr x (.tail _ m))
      (fun x m y h => sym x (.tail _ m) y (.tail _ h))
    have f : Clique H (H.verts.filter (E v)) := by
      refine ⟨List.Pairwise.filter _ t.simple.nodup, fun _ m => (List.mem_filter.mp m).1, ?_⟩
      intro x y mx my ne
      unfold Graph.Adj
      rw [same x (List.mem_filter.mp mx).1 y (List.mem_filter.mp my).1]
      exact all x mx y my ne
    let J := attach H v (H.verts.filter (E v))
    have u : KTree k J := .step t fresh f len
    have first (y) (my : y ∈ H.verts) : J.edge v y = E v y := by
      apply Bool.eq_iff_iff.mpr
      change J.Adj v y ↔ _
      rw [t.new_neighbors fresh f, List.mem_filter]
      simp [my]
    refine ⟨J,u,rfl,?_⟩
    intro x mx y my
    rcases List.mem_cons.mp mx with rfl | hx <;> rcases List.mem_cons.mp my with rfl | hy
    · exact Bool.eq_false_iff.mpr (fun a => (u.simple.ends a).2.2 rfl) |>.trans
        (irr _ (.head _)).symm
    · exact first y hy
    · rw [sym x (.tail _ hx) _ (.head _), ← first x hx]
      exact Bool.eq_iff_iff.mpr ⟨fun a => u.simple.symm a,fun a => u.simple.symm a⟩
    · rw [← same x hx y hy]
      apply Bool.eq_iff_iff.mpr
      change J.Adj x y ↔ H.Adj x y
      have nx : x ≠ v := fun e => fresh (e ▸ hx)
      have ny : y ≠ v := fun e => fresh (e ▸ hy)
      simp [J,attach_adj,nx,ny]

/-- Conversely the stored construction order is valid in the final table. -/
theorem readOrder (t : KTree k G)
    (same : ∀ x ∈ G.verts, ∀ y ∈ G.verts, G.edge x y = E x y) :
    Addition k E G.verts := by
  induction t with
  | @base s nd len =>
    refine .start nd len ?_
    intro x mx y my ne
    rw [← same x mx y my]
    exact complete_adj.mpr ⟨mx,my,ne⟩
  | @step H v s t fresh f len ih =>
    have old (x) (mx : x ∈ H.verts) (y) (my : y ∈ H.verts) : H.edge x y = E x y := by
      rw [← same x (.tail _ mx) y (.tail _ my)]
      apply Bool.eq_iff_iff.mpr
      change H.Adj x y ↔ (attach H v s).Adj x y
      have nx : x ≠ v := fun e => fresh (e ▸ mx)
      have ny : y ≠ v := fun e => fresh (e ▸ my)
      simp [attach_adj,nx,ny]
    have mem (y) : y ∈ H.verts.filter (E v) ↔ y ∈ s := by
      rw [List.mem_filter]
      have e (my : y ∈ H.verts) : E v y = true ↔ y ∈ s := by
        rw [← same v (.head _) y (.tail _ my)]
        exact t.new_neighbors fresh f y
      exact ⟨fun h => (e h.1).mp h.2,fun h => ⟨f.subset h,(e (f.subset h)).mpr h⟩⟩
    apply Addition.add (ih old) fresh
    · rw [← len]
      exact Nat.le_antisymm
        ((show (H.verts.filter (E v)).Nodup from List.Pairwise.filter _ t.simple.nodup).length_le_of_subset (fun x m => (mem x).mp m))
        (f.nodup.length_le_of_subset (fun x m => (mem x).mpr m))
    intro x mx y my ne
    rw [← old x (List.mem_filter.mp mx).1 y (List.mem_filter.mp my).1]
    exact f.pair ((mem x).mp mx) ((mem y).mp my) ne

/-- Only entries on V × V are used. -/
def induced (V : List Nat) (E : Table) : Graph :=
  ⟨V,fun x y => decide (x ∈ V ∧ y ∈ V) && E x y⟩

theorem restrict_eq (g : Simple G) (p : V.Perm G.verts)
    (same : ∀ x ∈ G.verts, ∀ y ∈ G.verts, G.edge x y = E x y) :
    (induced V E).edge = G.edge := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [induced,Bool.and_eq_true,decide_eq_true_eq,p.mem_iff]
  constructor
  · rintro ⟨⟨mx,my⟩,h⟩
    exact (same x mx y my).trans h
  intro h
  obtain ⟨mx,my,_⟩ := g.ends h
  exact ⟨⟨mx,my⟩,(same x mx y my).symm.trans h⟩

theorem tree_iff : Tree k V E ↔ IsKTree k (induced V E) := by
  constructor
  · rintro ⟨irr,sym,s,p,ord⟩
    obtain ⟨H,t,rfl,same⟩ := ord.represent
      (fun x m => irr x (p.mem_iff.mpr m))
      (fun x mx y my => sym x (p.mem_iff.mpr mx) y (p.mem_iff.mpr my))
    exact ⟨H,t,p,restrict_eq t.simple p same⟩
  rintro ⟨H,t,p,h⟩
  change V.Perm H.verts at p
  have same (x) (mx : x ∈ V) (y) (my : y ∈ V) : H.edge x y = E x y := by
    rw [← h]
    simp [induced,mx,my]
  refine ⟨?_,?_,H.verts,p,readOrder t (fun x mx y my =>
    same x (p.mem_iff.mpr mx) y (p.mem_iff.mpr my))⟩
  · intro x mx
    rw [← same x mx x mx]
    exact Bool.eq_false_iff.mpr (fun a => (t.simple.ends a).2.2 rfl)
  intro x mx y my
  rw [← same x mx y my,← same y my x mx]
  exact Bool.eq_iff_iff.mpr ⟨fun a => t.simple.symm a,fun a => t.simple.symm a⟩

theorem valid_iff (t : Tree k V E) (positive : 0 < k) (c : Nat → Fin n) :
    Valid V E c ↔ ProperOdd (induced V E) c := by
  obtain ⟨H,b,p,h⟩ := tree_iff.mp t
  change V.Perm H.verts at p
  have adj (x y) : (induced V E).Adj x y ↔ x ∈ V ∧ y ∈ V ∧ E x y = true := by
    simp [Graph.Adj,induced,and_assoc]
  have nb (x) (mx : x ∈ V) : ∃ y ∈ V, E x y = true := by
    obtain ⟨y,e⟩ := b.no_isolated positive x (p.mem_iff.mp mx)
    exact ⟨y,((adj x y).mp (by simpa only [Graph.Adj,h] using e)).2⟩
  have count (c : Nat → Fin n) (x) (mx : x ∈ V) (i : Fin n) :
      multiplicity (induced V E) c x i =
      ((V.filter (E x)).filter (fun y => c y == i)).length := by
    rw [multiplicity,List.countP_eq_length_filter,List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro y my
    change y ∈ V at my
    simp [induced,mx,my,Bool.and_comm]
  constructor
  · rintro ⟨a,d⟩
    refine ⟨?_,?_⟩
    · intro x y e
      obtain ⟨mx,my,q⟩ := (adj x y).mp e
      exact a x mx y my q
    intro x mx
    obtain ⟨i,z⟩ := d x mx (nb x mx)
    exact ⟨i,by rw [count c x mx]; exact z⟩
  rintro ⟨a,d⟩
  refine ⟨fun x mx y my e => a ((adj x y).mpr ⟨mx,my,e⟩),?_⟩
  intro x mx _
  obtain ⟨i,z⟩ := d x mx
  exact ⟨i,by rw [← count c x mx]; exact z⟩

theorem admits_iff (t : Tree k V E) (positive : 0 < k) :
    Admits V E n ↔ OddColorable (induced V E) n :=
  exists_congr (fun c => valid_iff t positive c)

/-- A solver taking only the final vertex list, adjacency table and parameter. -/
def solve (V : List Nat) (E : Table) (k : Nat) :=
  optimalColoring (induced V E) k

theorem solve_correct (t : Tree k V E) (positive : 0 < k) :
    ∃ n, ∃ c : Nat → Fin n, solve V E k = some ⟨n,c⟩ ∧
      Valid V E c ∧ ∀ m, Admits V E m → n ≤ m := by
  obtain ⟨c,h,ok,best⟩ := (tree_iff.mp t).solver_correct positive
  exact ⟨_,c,h,(valid_iff t positive c).mpr ok,
    fun m h' => best.2 m ((admits_iff t positive).mp h')⟩

/-- Conjecture 6 and its sharpness in the original addition-order formulation. -/
theorem sharp (k : Nat) (positive : 0 < k) :
    (∀ V E, Tree k V E → Admits V E (k+2)) ∧
    (∃ V E, Tree k V E ∧ Admits V E (k+2) ∧ ∀ n, Admits V E n → k+2 ≤ n) := by
  constructor
  · intro V E t
    exact (admits_iff t positive).mpr ((tree_iff.mp t).odd_k_plus_two positive)
  obtain ⟨G,t,ok,lower⟩ := (sharp_unordered k positive).2
  have eq : induced G.verts G.edge = G := by
    have e := restrict_eq t.simple (.refl _) (E := G.edge) (fun _ _ _ _ => rfl)
    cases G
    exact congrArg (Graph.mk _) e
  have orig : Tree k G.verts G.edge := tree_iff.mpr (eq.symm ▸ t)
  have equiv (n) : Admits G.verts G.edge n ↔ OddColorable G n := by
    rw [admits_iff orig positive,eq]
  exact ⟨_,_,orig,(equiv _).mpr ok,fun n h => lower n ((equiv n).mp h)⟩

end KashimaOzeki
