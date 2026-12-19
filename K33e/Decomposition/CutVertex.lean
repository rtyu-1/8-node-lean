import K33e.Graph.Connectivity
import K33e.Weights.GeoTorso
import K33e.Protocol.Replay

/-!
# Reduction at cut vertices

Keep one side of a separation at a time and map the other side to the
common vertex. Every distance is the sum of the two projected distances.
Thus adding the two replay inequalities preserves the price of every
physical symbol and the distance coefficient of every original session.
-/

noncomputable section

namespace K33e

open Protocol
open scoped Classical

variable {V U : Type} {G : Graph V} {d : V → V → ℝ} {x y : V}

theorem Geodesic.relay (p : Geodesic d G x y) (m : Protection.Metric d) :
    ∃ path, Relay G d x y path (d x y) := by
  induction p with
  | stay x => exact ⟨[], by rw [m.diag]; exact .stay x⟩
  | step e _ eq ih =>
    obtain ⟨path, r⟩ := ih
    rw [eq]
    exact ⟨_, .step e r⟩

/-- An intrinsic metric permits replay between any two image vertices. -/
theorem Protocol.PriceBound.pullIntrinsic {H : Graph U} (b : PriceBound G d)
    (m : Protection.Metric d) (geo : Intrinsic d G) (f : U → V) :
    PriceBound H (fun x y => d (f x) (f y)) :=
  b.pull f (fun _ _ _ => (geo _ _).relay m)

namespace CutVertex

variable {a : V} {L : V → Prop}

/-- Projection to a block side, fixing all vertices on that side. -/
def project (s : Side G a a L) (x : V) : Subtype L :=
  if hx : L x then ⟨x,hx⟩ else ⟨a,s.left⟩

theorem project_left (s : Side G a a L) (hx : L x) : (project s x).val = x := by
  simp [project, hx]

theorem project_out (s : Side G a a L) (hx : ¬ L x) : (project s x).val = a := by
  simp [project, hx]

theorem opposite_left (s : Side G a a L) (sym : Undirected G) (hx : L x) :
    (project (s.otherSide sym) x).val = a := by
  by_cases h : other L a a x
  · rw [project_left _ h]
    exact (h.resolve_left (fun n => n hx)).elim id id
  · exact project_out _ h

theorem opposite_out (s : Side G a a L) (sym : Undirected G) (hx : ¬ L x) :
    (project (s.otherSide sym) x).val = x := project_left _ (Or.inl hx)

/-- A shortest path between opposite sides must pass through a. -/
theorem split_distance (s : Side G a a L) (sym : Undirected G) (m : Protection.Metric d)
    (geo : Intrinsic d G) :
    d = fun x y => d (project s x).val (project s y).val +
      d (project (s.otherSide sym) x).val (project (s.otherSide sym) y).val := by
  funext x y
  by_cases hx : L x
  · rw [project_left s hx, opposite_left s sym hx]
    by_cases hy : L y
    · rw [project_left s hy, opposite_left s sym hy, m.diag, add_zero]
    · rw [project_out s hy, opposite_out s sym hy]
      exact (s.via sym m geo hx hy).elim id id
  · rw [project_out s hx, opposite_out s sym hx]
    by_cases hy : L y
    · rw [project_left s hy, opposite_left s sym hy, m.sym x y, m.sym a y, m.sym x a]
      exact (s.via sym m geo hy hx).elim id id
    · rw [project_out s hy, opposite_out s sym hy, m.diag, zero_add]

theorem restrict_metric (m : Protection.Metric d) (L : V → Prop) :
    Protection.Metric (fun x y : Subtype L => d x.val y.val) :=
  ⟨fun _ _ => m.nonneg _ _, fun _ => m.diag _, fun _ _ => m.sym _ _,
    fun _ _ _ => m.tri _ _ _⟩

theorem merge (s : Side G a a L) (sym : Undirected G)
    (m : Protection.Metric d) (geo : Intrinsic d G)
    (left : PriceBound (torso G a a L) (fun x y => d x.val y.val))
    (right : PriceBound (torso G a a (other L a a)) (fun x y => d x.val y.val)) :
    PriceBound G d := by
  have l : PriceBound G (fun x y => d (project s x).val (project s y).val) :=
    left.pullIntrinsic (H := G) (restrict_metric m L) (s.intrinsic sym m geo) (project s)
  have r : PriceBound G (fun x y => d (project (s.otherSide sym) x).val
      (project (s.otherSide sym) y).val) :=
    right.pullIntrinsic (H := G) (restrict_metric m (other L a a))
      ((s.otherSide sym).intrinsic sym m geo) (project (s.otherSide sym))
  rw [split_distance s sym m geo]
  intro I A sessions src dst bits err es h
  exact PriceBound.add @l @r h

/-- The terminal assertion is needed only for simple, two-connected
graphs. The deletion convention includes an isolated vertex and a bridge. -/
def Blocks : Prop :=
  ∀ {W : Type} {H : Graph W} {f : W → W → ℝ}, Enumerated W → Undirected H →
    Loopless H → JFree H → TwoConnected H → Protection.Metric f → Intrinsic f H →
    PriceBound H f

theorem cut (conn : Connected G) (fail : ¬ TwoConnected G) :
    ∃ a L, Side G a a L := by
  by_contra no
  apply fail
  refine ⟨conn, ?_⟩
  intro a
  have ok : Linked G (fun x => x ≠ a ∧ x ≠ a) := by
    by_contra n
    obtain ⟨C, part⟩ := partOfNotLinked n
    exact no ⟨a, _, part.toSide⟩
  intro x y hx hy
  exact (ok ⟨hx,hx⟩ ⟨hy,hy⟩).weaken (fun _ h => h.1)

private theorem bounded (blocks : Blocks) (n : ℕ) (xs : List V) (size : xs.length ≤ n)
    (all : ∀ x, x ∈ xs) (sym : Undirected G) (loop : Loopless G)
    (free : JFree G) (conn : Connected G) (m : Protection.Metric d) (geo : Intrinsic d G) :
    PriceBound G d := by
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases bi : TwoConnected G
    · exact blocks ⟨xs,all⟩ sym loop free bi m geo
    obtain ⟨a, L, s⟩ := cut conn bi
    have side : ∀ {P : V → Prop}, Side G a a P →
        PriceBound (torso G a a P) (fun x y => d x.val y.val) := by
      intro P sh
      obtain ⟨ys, smaller, covers⟩ := enumerate_side P sh.outside xs all
      exact ih ys.length (lt_of_lt_of_le smaller size) ys le_rfl covers
        (torso_sym sym) (torso_simple loop) (sh.jFree sym (fun h => False.elim (h rfl)) free)
        (sh.connected sym conn) (restrict_metric m P) (sh.intrinsic sym m geo)
    exact merge s sym m geo (side s) (side (s.otherSide sym))

theorem connected (blocks : Blocks) (enum : Enumerated V) (sym : Undirected G)
    (loop : Loopless G) (free : JFree G) (conn : Connected G)
    (m : Protection.Metric d) (geo : Intrinsic d G) : PriceBound G d := by
  obtain ⟨xs, all⟩ := enum
  exact bounded blocks xs.length xs le_rfl all sym loop free conn m geo

/-- Loops can be removed from any geodesic before replay. -/
def eraseLoops (G : Graph V) : Graph V := fun x y => G x y ∧ x ≠ y

theorem erase_geodesic (p : Geodesic d G x y) : Geodesic d (eraseLoops G) x y := by
  induction p with
  | stay x => exact .stay _
  | @step x z y e _ eq ih =>
    by_cases h : x = z
    · exact h.symm ▸ ih
    · exact .step ⟨e,h⟩ ih eq

theorem erase_minor (G : Graph V) : Minor (eraseLoops G) G := by
  refine ⟨fun i x => i = x, fun i => ⟨i,rfl⟩, fun _ _ _ h k => h.trans k.symm, ?_, ?_⟩
  · rintro i x y rfl rfl
    exact .stay rfl
  · intro i j h
    exact ⟨i,j,rfl,rfl,h.1⟩

theorem connected_with_loops (blocks : Blocks) (enum : Enumerated V) (sym : Undirected G)
    (free : JFree G) (conn : Connected G) (m : Protection.Metric d) (geo : Intrinsic d G) :
    PriceBound G d := by
  have geo' : Intrinsic d (eraseLoops G) := fun x y => erase_geodesic (geo x y)
  have conn' : Connected (eraseLoops G) := by
    intro x y _ _
    apply (conn (x := x) (y := y) trivial trivial).project id (fun _ _ => trivial)
    intro u v _ _ e
    by_cases h : u = v
    · subst v
      exact .stay trivial
    exact .hop trivial trivial ⟨e,h⟩
  have bound : PriceBound (eraseLoops G) d := connected blocks enum
    (fun _ _ h => ⟨sym h.1, Ne.symm h.2⟩) (fun _ h => h.2 rfl)
    (free.ofMinor (erase_minor G)) conn' m geo'
  intro I A sessions src dst bits err es h
  exact PriceBound.pullIntrinsic @bound m geo' id h

end CutVertex
end K33e
