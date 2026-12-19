import K33e.Routing.Price

/-!
# Projection onto a connected component

Keep every physical edge identity and send the endpoints of all foreign
edges to one fixed vertex. Foreign edges become loops and so cannot occur
in a simple path. The projected metric is intrinsic and contributes zero
cost to all original edges outside this component.
-/

noncomputable section

namespace K33e.Cost.Component

open Protocol LP CutVertex
open scoped Classical

variable {E V : Type} {edges : List E} {ends : E → V × V} {G : Graph V} {k x y : V}

def reach (G : Graph V) (x : V) := Walk G (fun _ => True) x

theorem reach_refl (G : Graph V) (x : V) : reach G x x := .stay trivial

theorem reach_eq (sym : Undirected G) (h : reach G x y) : reach G x = reach G y := by
  funext z
  exact propext ⟨fun p => .join (h.reverse sym) p, fun p => .join h p⟩

def rep (G : Graph V) (x : V) : V :=
  Classical.choose (show ∃ k, reach G x k from ⟨x,reach_refl G x⟩)

theorem reaches_rep (G : Graph V) (x : V) : reach G x (rep G x) :=
  Classical.choose_spec (show ∃ k, reach G x k from ⟨x,reach_refl G x⟩)

theorem same_rep (sym : Undirected G) (h : reach G x y) : rep G x = rep G y := by
  unfold rep
  congr 1
  exact reach_eq sym h

theorem same_component (sym : Undirected G) (h : rep G x = rep G y) : reach G x y := by
  have := reaches_rep G x
  rw [h] at this
  exact .join this ((reaches_rep G y).reverse sym)

def project (G : Graph V) (k x : V) : Subtype (reach G k) :=
  if h : reach G k x then ⟨x,h⟩ else ⟨k,reach_refl G k⟩

theorem fix (x : Subtype (reach G k)) : project G k x.val = x := by
  simp [project, x.property]

theorem keep (h : reach G k x) : (project G k x).val = x := by simp [project,h]

theorem collapse (h : ¬ reach G k x) : (project G k x).val = k := by simp [project,h]

/-- Projected physical endpoints, preserving the edge enumeration. -/
def mapped (edges : List E) (ends : E → V × V) (k : V) (e : E) :=
  (project (edgeGraph edges ends) k (ends e).1, project (edgeGraph edges ends) k (ends e).2)

theorem project_hop (k : V) {e : E} (h : Hop ends e x y) :
    Hop (mapped edges ends k) e (project (edgeGraph edges ends) k x)
      (project (edgeGraph edges ends) k y) := by
  rcases h with h | h
  · exact .inl (by simp [mapped,h])
  · exact .inr (by simp [mapped,h])

theorem connected (edges : List E) (ends : E → V × V) (k : V) :
    LP.Connected edges (mapped edges ends k) := by
  intro u v
  have w := (u.property.reverse (edgeGraph_symm edges ends)).join v.property
  have h : Walk (edgeGraph edges (mapped edges ends k)) (fun _ => True)
      (project (edgeGraph edges ends) k u.val) (project (edgeGraph edges ends) k v.val) := by
    apply w.project _ (fun _ _ => trivial)
    rintro x y _ _ ⟨e, he, hop⟩
    exact .hop trivial trivial ⟨e, he, project_hop _ hop⟩
  rwa [fix, fix] at h

theorem reaches_iff (sym : Undirected G) (h : G x y) : reach G k x ↔ reach G k y :=
  ⟨fun hx => .join hx (.hop trivial trivial h), fun hy => .join hy (.hop trivial trivial (sym h))⟩

theorem edge_iff {e : E} (he : e ∈ edges) :
    reach (edgeGraph edges ends) k (ends e).1 ↔ reach (edgeGraph edges ends) k (ends e).2 :=
  reaches_iff (edgeGraph_symm edges ends) ⟨e,he,.inl rfl⟩

theorem lift_hop {e : E} {u v : Subtype (reach (edgeGraph edges ends) k)} (he : e ∈ edges)
    (h : Hop (mapped edges ends k) e u v) (ne : u ≠ v) :
    Hop ends e u.val v.val := by
  have inC : reach (edgeGraph edges ends) k (ends e).1 := by
    by_contra out
    have out' := mt (edge_iff (k := k) (ends := ends) he).mpr out
    have eq : (mapped edges ends k e).1 = (mapped edges ends k e).2 :=
      Subtype.ext ((collapse out).trans (collapse out').symm)
    rcases h with h | h <;> rw [h] at eq
    · exact ne eq
    · exact ne eq.symm
  have inC' := (edge_iff (k := k) (ends := ends) he).mp inC
  have eq : ((mapped edges ends k e).1.val, (mapped edges ends k e).2.val) = ends e := by
    simp [mapped, keep inC, keep inC']
  rcases h with h | h <;> rw [h] at eq
  · exact .inl eq.symm
  · exact .inr eq.symm

theorem lift_simple {u v : Subtype (reach (edgeGraph edges ends) k)} {p : List E}
    (h : Simple edges (mapped edges ends k) u v p) : Simple edges ends u.val v.val p := by
  induction h with
  | stay => exact .stay
  | @step u v z e p he hop ne _ fresh ih =>
    refine .step he (lift_hop he hop ne) (fun h => ne (Subtype.ext h)) ih ?_
    intro f hf touch
    apply fresh f hf
    rcases touch with h | h
    · exact .inl (by simp [mapped,h,fix])
    · exact .inr (by simp [mapped,h,fix])

theorem projection_minor (edges : List E) (ends : E → V × V) (k : V) :
    Minor (eraseLoops (edgeGraph edges (mapped edges ends k))) (edgeGraph edges ends) := by
  refine ⟨fun i x => i.val = x, fun i => ⟨i.val,rfl⟩,
    fun _ _ _ h j => Subtype.ext (h.trans j.symm), ?_, ?_⟩
  · rintro i x y rfl rfl
    exact .stay rfl
  · rintro i j ⟨⟨e, he, hop⟩, ne⟩
    exact ⟨i.val, j.val, rfl, rfl, e, he, lift_hop he hop ne⟩

def distance (edges : List E) (ends : E → V × V) (price : E → ℝ) (k x y : V) :=
  LP.dist edges (mapped edges ends k) price (project (edgeGraph edges ends) k x)
    (project (edgeGraph edges ends) k y)

variable {price : E → ℝ}

theorem local_bound (blocks : Blocks) (enum : Enumerated V) (free : JFree (edgeGraph edges ends))
    (nd : edges.Nodup) (hp : nonneg edges price) (k : V) :
    PriceBound (edgeGraph edges ends) (distance edges ends price k) := by
  let H := edgeGraph edges (mapped edges ends k)
  let π := project (edgeGraph edges ends) k
  let d := LP.dist edges (mapped edges ends k) price
  have conn := connected edges ends k
  have m : Protection.Metric d := metric conn hp
  have geo : Intrinsic d (eraseLoops H) := fun x y => erase_geodesic (intrinsic conn nd hp x y)
  have points : Enumerated (Subtype (reach (edgeGraph edges ends) k)) := by
    obtain ⟨xs, all⟩ := enum
    exact ⟨xs.map π, fun x => List.mem_map.mpr ⟨x.val, all x.val, fix x⟩⟩
  have linked : K33e.Connected (eraseLoops H) := by
    intro x y _ _
    have walk := geo x y
    clear geo
    induction walk with
    | stay => exact .stay trivial
    | step e _ _ ih => exact .join (.hop trivial trivial e) ih
  have b : PriceBound (eraseLoops H) d := CutVertex.connected blocks points
    (fun _ _ h => ⟨edgeGraph_symm edges _ h.1,Ne.symm h.2⟩)
    (fun _ h => h.2 rfl) (free.ofMinor (projection_minor edges ends k)) linked m geo
  intro I A sessions src dst bits err es run
  exact PriceBound.pullIntrinsic @b m geo π run

theorem local_path (k : V) (price : E → ℝ) (hx : reach (edgeGraph edges ends) k x)
    (hy : reach (edgeGraph edges ends) k y) :
    ∃ p ∈ routes edges ends x y, cost edges price p = distance edges ends price k x y := by
  obtain ⟨p, path, eq⟩ := dist_attained (connected edges ends k) price
    (project (edgeGraph edges ends) k x) (project (edgeGraph edges ends) k y)
  have orig := lift_simple (mem_routes.mp path)
  rw [keep hx, keep hy] at orig
  exact ⟨p, mem_routes.mpr orig, eq⟩

end K33e.Cost.Component
