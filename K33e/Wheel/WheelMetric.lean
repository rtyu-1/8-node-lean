import K33e.Weights.Geodesic
import K33e.Graph.WheelOrder
import K33e.Wheel.WheelTheta

/-! Exact circular coordinates for the rim of an arbitrary wheel with
tight nonnegative edge prices. Zero circumference and repeated coordinates
are allowed. -/
namespace K33e
noncomputable section
open Wheel.Theta

variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V}
  {d : V → V → ℝ}

structure WheelCoordinates (d : V → V → ℝ) (h : V) (k : Nat) (r : Nat → V)
    (m : ℝ) (t p : V → ℝ) : Prop where
  nonneg : 0 ≤ m
  bounds : ∀ x, x ≠ h → 0 ≤ t x ∧ t x ≤ 2*m
  radius : ∀ x, p x = d x h
  mono : ∀ i j, i ≤ j → j < k → t (r i) ≤ t (r j)
  start : t (r 0) = 0
  step : ∀ i, i+1 < k → t (r (i+1)) = t (r i) + d (r i) (r (i+1))
  last : t (r (k-1)) + d (r (k-1)) (r 0) = 2*m
  lip : ∀ x y, x ≠ h → y ≠ h → |p x-p y| ≤ circleDist m (t x) (t y)
  dist : ∀ x y, x ≠ h → y ≠ h → d x y = min (circleDist m (t x) (t y)) (p x+p y)


theorem Wheel.Theta.circle_tri {m x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 2*m)
    (hy : 0 ≤ y ∧ y ≤ 2*m) (hz : 0 ≤ z ∧ z ≤ 2*m) :
    circleDist m x y ≤ circleDist m x z + circleDist m z y := by
  unfold circleDist
  have xy := abs_sub_le x z y
  have xz := abs_sub_le x y z
  have zy := abs_sub_le z x y
  rw [abs_sub_comm y z] at xz
  rw [abs_sub_comm z x] at zy
  rcases le_total |x-z| (2*m - |x-z|) with h|h <;>
    rcases le_total |z-y| (2*m - |z-y|) with g|g
  · rw [min_eq_left h, min_eq_left g]
    exact le_trans (min_le_left _ _) xy
  · rw [min_eq_left h, min_eq_right g]
    exact le_trans (min_le_right _ _) (by linarith only [zy])
  · rw [min_eq_right h, min_eq_left g]
    exact le_trans (min_le_right _ _) (by linarith only [xz])
  · rw [min_eq_right h, min_eq_right g]
    apply le_trans (min_le_left _ _)
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith only [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

private def position (d : V → V → ℝ) (r : Nat → V) : Nat → ℝ
  | 0 => 0
  | i+1 => position d r i + d (r i) (r (i+1))

private theorem pos_upper (metric : Protection.Metric d) {i j : Nat} (le : i ≤ j) :
    d (r i) (r j) ≤ position d r j - position d r i := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i; rw [metric.diag, sub_self]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; rw [metric.diag, sub_self]
    rw [position]
    linarith only [ih (by omega), metric.tri (r i) (r (j+1)) (r j)]

private theorem pos_mono (metric : Protection.Metric d) {i j : Nat} (le : i ≤ j) :
    position d r i ≤ position d r j :=
  sub_nonneg.mp ((metric.nonneg _ _).trans (pos_upper metric le))

private def half (d : V → V → ℝ) (r : Nat → V) (k : Nat) : ℝ :=
  (position d r (k-1) + d (r (k-1)) (r 0)) / 2

private theorem pos_circle (metric : Protection.Metric d) {i j : Nat} (le : i ≤ j)
    (lt : j < k) :
    d (r i) (r j) ≤ circleDist (half d r k) (position d r i) (position d r j) := by
  unfold circleDist half
  rw [abs_of_nonpos (sub_nonpos.mpr (pos_mono metric le)), neg_sub]
  refine le_min (pos_upper metric le) ?_
  have p := pos_upper (r := r) metric (Nat.zero_le i)
  rw [position] at p
  linarith only [p, pos_upper (r := r) metric (by omega : j ≤ k-1),
    metric.tri (r i) (r j) (r 0), metric.tri (r 0) (r j) (r (k-1)),
    metric.sym (r i) (r 0), metric.sym (r 0) (r (k-1)), metric.sym (r (k-1)) (r j)]


private theorem pos_edge (metric : Protection.Metric d) {i j : Nat}
    (li : i < k) (lj : j < k) (e : RimEdge k i j) :
    circleDist (half d r k) (position d r i) (position d r j) ≤ d (r i) (r j) := by
  have step : ∀ n, |position d r n - position d r (n+1)| ≤ d (r n) (r (n+1)) := by
    intro n
    rw [abs_of_nonpos (sub_nonpos.mpr (pos_mono metric (Nat.le_succ n))), position]
    linarith only
  have close : 2 * half d r k - |position d r 0 - position d r (k-1)| ≤
      d (r 0) (r (k-1)) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (pos_mono metric (Nat.zero_le _)))]
    unfold half
    rw [position]
    linarith only [metric.sym (r 0) (r (k-1))]
  unfold circleDist
  rcases e with e | e | ⟨e, f⟩ | ⟨e, f⟩
  · subst j; exact le_trans (min_le_left _ _) (step _)
  · subst i; rw [metric.sym, abs_sub_comm]; exact le_trans (min_le_left _ _) (step _)
  · subst i; rw [show j = k-1 by omega]; exact le_trans (min_le_right _ _) close
  · subst j; rw [show i = k-1 by omega, metric.sym, abs_sub_comm]
    exact le_trans (min_le_right _ _) close

private theorem on_shortest {t : V → ℝ} {m : ℝ} {x y : V} (path : Geodesic d G x y)
    (metric : Protection.Metric d) (bounds : ∀ x, x ≠ h → 0 ≤ t x ∧ t x ≤ 2*m)
    (edge : ∀ x y, x ≠ h → y ≠ h → G x y → circleDist m (t x) (t y) ≤ d x y) :
    x ≠ h → y ≠ h → circleDist m (t x) (t y) ≤ d x y ∨ d x h + d y h ≤ d x y := by
  induction path with
  | stay x =>
    intro _ _
    left
    unfold circleDist
    apply le_trans (min_le_left _ _)
    rw [metric.diag, sub_self, abs_zero]
  | @step x z y e _ eq ih =>
    intro nx ny
    by_cases zh : z = h
    · subst z; right; rw [eq, metric.sym y h]
    rcases ih zh ny with arc | hub
    · left
      exact le_trans (circle_tri (bounds x nx) (bounds y ny) (bounds z zh))
        (by rw [eq]; exact add_le_add (edge _ _ nx zh e) arc)
    · right
      linarith only [metric.tri x h z, eq, hub]


theorem WheelOrder.coordinates (w : WheelOrder G h k r) (metric : Protection.Metric d)
    (geo : Intrinsic d G) :
    ∃ m t p, WheelCoordinates d h k r m t p := by
  classical
  have size := w.size
  have choose : ∀ x : V, ∃ i, x ≠ h → i < k ∧ r i = x := by
    intro x
    rcases w.cover x with eq | ⟨i, l, e⟩
    · exact ⟨0, fun n => False.elim (n eq)⟩
    · exact ⟨i, fun _ => ⟨l, e⟩⟩
  let t := fun x => position d r (Classical.choose (choose x))
  let m := half d r k
  have coord : ∀ i, i < k → t (r i) = position d r i := by
    intro i lt
    obtain ⟨l, eq⟩ := Classical.choose_spec (choose (r i)) (w.outside lt)
    exact congrArg (position d r) (w.injective l lt eq)
  have start : t (r 0) = 0 := coord 0 (by omega)
  have last : t (r (k-1)) + d (r (k-1)) (r 0) = 2*m := by
    rw [coord _ (by omega)]; unfold m half; ring
  have mono : ∀ i j, i ≤ j → j < k → t (r i) ≤ t (r j) := by
    intro i j le lt
    rw [coord _ (by omega), coord _ lt]
    exact pos_mono metric le
  have nonneg : 0 ≤ m := by
    linarith only [last, start, mono 0 (k-1) (by omega) (by omega), metric.nonneg (r (k-1)) (r 0)]
  have bounds : ∀ x, x ≠ h → 0 ≤ t x ∧ t x ≤ 2*m := by
    intro x nx
    obtain ⟨i, li, rfl⟩ := (w.cover x).resolve_left nx
    constructor
    · rw [← start]; exact mono 0 i (by omega) li
    · linarith only [mono i (k-1) (by omega) (by omega), last, metric.nonneg (r (k-1)) (r 0)]
  have upper : ∀ x y, x ≠ h → y ≠ h → d x y ≤ circleDist m (t x) (t y) := by
    intro x y nx ny
    obtain ⟨i, li, rfl⟩ := (w.cover x).resolve_left nx
    obtain ⟨j, lj, rfl⟩ := (w.cover y).resolve_left ny
    rw [coord _ li, coord _ lj]
    rcases le_total i j with le | le
    · exact pos_circle metric le lj
    · rw [metric.sym, circleDist, abs_sub_comm]; exact pos_circle metric le li
  have edge : ∀ x y, x ≠ h → y ≠ h → G x y → circleDist m (t x) (t y) ≤ d x y := by
    intro x y nx ny e
    obtain ⟨i, li, rfl⟩ := (w.cover x).resolve_left nx
    obtain ⟨j, lj, rfl⟩ := (w.cover y).resolve_left ny
    rw [coord _ li, coord _ lj]
    exact pos_edge metric li lj ((w.rim li lj).mp e)
  refine ⟨m, t, (fun x => d x h), nonneg, bounds, (fun _ => rfl), mono,
    start, ?_, last, ?_, ?_⟩
  · intro i l
    rw [coord _ l, coord _ (by omega)]
    exact position.eq_2 _ _ _
  · intro x y nx ny
    apply le_trans _ (upper x y nx ny)
    rw [abs_le]
    constructor <;> linarith only [metric.tri x h y, metric.tri y h x, metric.sym x y]
  · intro x y nx ny
    apply le_antisymm
    · exact le_min (upper x y nx ny) (by rw [metric.sym y h]; exact metric.tri x y h)
    · exact min_le_iff.mpr (on_shortest (geo x y) metric bounds edge nx ny)

end
end K33e
