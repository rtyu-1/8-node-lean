import K33e.Wheel.WheelProfile
import K33e.Wheel.WheelLow

/-!
# The base case after all positive profile excursions are removed

Place the two copies of the grid on opposite half-circles. Comparing a
vertex to the antipode of a second vertex gives the upper bound on the
sum of their spoke lengths. The low-profile interval cuts then realize
every distance simultaneously.
-/

namespace K33e.Wheel.Profile
noncomputable section
open Theta

variable {X : Grid} {A : Data} {x y : Vertex}

def Data.position (A : Data) (x : Vertex) := A.t x.2 + (if x.1 then A.m else 0)

theorem Good.position_bounds (h : Good X A) (hx : x.2 ∈ X.pts) :
    0 ≤ A.position x ∧ A.position x ≤ 2*A.m := by
  have bounds := h.bounds hx
  unfold Data.position
  split <;> constructor <;> linarith

private theorem arc_same {m u v : ℝ} (hu : 0 ≤ u ∧ u ≤ m) (hv : 0 ≤ v ∧ v ≤ m)
    (r : ℝ) : circleDist m (u+r) (v+r) = |u-v| := by
  rw [circleDist, add_sub_add_right_eq_sub]
  have e : |u-v| ≤ m := abs_le.mpr (by constructor <;> linarith)
  exact min_eq_left (by linarith)

private theorem arc_different {m u v : ℝ} (hu : 0 ≤ u ∧ u ≤ m) (hv : 0 ≤ v ∧ v ≤ m) :
    circleDist m (u+m) (v+0) = m - |u-v| := by
  rw [circleDist, abs_of_nonneg (by linarith : 0 ≤ u+m-(v+0)), min_def, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem Good.circle_arc (h : Good X A) (hx : x.2 ∈ X.pts) (hy : y.2 ∈ X.pts) :
    circleDist A.m (A.position x) (A.position y) = A.arc x y := by
  have bx := h.bounds hx
  have by' := h.bounds hy
  unfold Data.position Data.arc
  cases ex : x.1 <;> cases ey : y.1 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false]
  · exact arc_same bx by' _
  · rw [circleDist, abs_sub_comm, ← circleDist]
    exact (arc_different by' bx).trans (by rw [abs_sub_comm])
  · exact arc_different bx by'
  · exact arc_same bx by' _

theorem Good.cap_arc (h : Good X A) (hx : x.2 ∈ X.pts) (hy : y.2 ∈ X.pts) :
    A.p x.1 x.2 + A.p y.1 y.2 ≤ 2*A.m - A.arc x y := by
  have antipode : A.arc x (!y.1, y.2) = A.m - A.arc x y := by
    unfold Data.arc
    cases ex : x.1 <;> cases ey : y.1 <;> simp
  have lip := h.spokes (x := x) (y := (!y.1, y.2)) hx hy
  rw [antipode] at lip
  linarith [h.cap _ hy y.1, (abs_le.mp lip).2]

def Grid.vertices (X : Grid) : List Vertex :=
  X.pts.toList.flatMap fun r => [(false,r),(true,r)]

theorem Grid.mem_vertices : x ∈ X.vertices ↔ x.2 ∈ X.pts := by
  rcases x with ⟨b,r⟩
  cases b <;> simp [Grid.vertices]

private theorem erase_zero (ts : List (Term (Option Vertex) ℝ))
    (pos : ∀ z ∈ ts, 0 ≤ z.cost) (u v : Option Vertex) :
    sumDist (ts.filter (fun z => decide (0 < z.cost))) u v = sumDist ts u v := by
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    have tail := ih (fun t ht => pos t (List.mem_cons_of_mem _ ht))
    by_cases p : 0 < z.cost
    · simp only [List.filter_cons, decide_eq_true_eq, if_pos p, sumDist, blend, tail]
    · have eq := le_antisymm (le_of_not_gt p) (pos z List.mem_cons_self)
      simp only [List.filter_cons, decide_eq_true_eq, if_neg (lt_irrefl (0 : ℝ)), sumDist, blend,
        tail, eq, zero_mul, zero_add]

theorem base (h : Good X A) (hp : ∀ x ∈ X.pts, ∀ i, 0 ≤ A.p i x)
    (hz : ∀ x ∈ X.pts, A.g x = 0) : Decomposes X A := by
  have hm : 0 ≤ A.m := (h.bounds X.start_mem).1.trans (h.bounds X.start_mem).2
  obtain ⟨ts, valid, radial, rim⟩ := low_expansion_total X.vertices A.m A.position
    (fun x => A.p x.1 x.2) hm
    (fun _ hx => h.position_bounds (Grid.mem_vertices.mp hx))
    (by
      intro x hx
      have mem := Grid.mem_vertices.mp hx
      exact ⟨hp _ mem _, by linarith [h.cap _ mem x.1, hp _ mem (!x.1)]⟩)
    (by
      intro x hx y hy
      rw [Grid.mem_vertices] at hx hy
      rw [h.circle_arc hx hy]
      exact h.spokes hx hy)
    (by
      intro x hx y hy
      rw [Grid.mem_vertices] at hx hy
      rw [h.circle_arc hx hy]
      exact h.cap_arc hx hy)
  have eq := erase_zero ts (fun z hz => (valid z hz).1)
  refine ⟨ts.filter (fun z => decide (0 < z.cost)), ?_, ?_, ?_⟩
  · intro z hmem
    obtain ⟨mem,positive⟩ := List.mem_filter.mp hmem
    obtain ⟨_,kind,hub,labels⟩ := valid z mem
    refine ⟨of_decide_eq_true positive, .inl ⟨kind,hub,?_⟩⟩
    rintro (_|x)
    · rw [hub]; decide
    · exact labels x
  · intro x hx
    rw [eq, radial _ (Grid.mem_vertices.mpr hx), Data.rad, hz _ hx, add_zero]
  · intro x hx y hy
    rw [eq, rim _ (Grid.mem_vertices.mpr hx) _ (Grid.mem_vertices.mpr hy),
      h.circle_arc hx hy]
    rfl

end
end K33e.Wheel.Profile
