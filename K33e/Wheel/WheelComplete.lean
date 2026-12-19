import K33e.Wheel.WheelDecomposition
import K33e.Wheel.WheelCertified
import K33e.Weights.Orientation

/-! # Wheel certificates for arbitrary real edge lengths
The distance is any pseudometric realized by geodesics in the wheel.
The same nonnegative rows protect all rim edges simultaneously.
-/
namespace K33e.Wheel
open K33e.Protection

variable {V : Type} {G M : Graph V} {h : V} {k : Nat} {r : Nat → V}
  {D : V → V → ℝ}

theorem certify (w : WheelOrder G h k r) (sym : Undirected G) (loop : Loopless G)
    (metric : Protection.Metric D) (geo : Intrinsic D G) :
    Certified D G (clockwise r k) := by
  obtain ⟨ts, pure, eq⟩ := pure_expansion w metric geo
  exact certify_pure w sym loop geo ts pure eq

/-- Marks can be specified in either direction and may include both
orientations of an edge. -/
theorem certify_marks (w : WheelOrder G h k r) (sym : Undirected G) (loop : Loopless G)
    (metric : Protection.Metric D) (geo : Intrinsic D G)
    (marked : ∀ x y, M x y → G x y ∧ x ≠ h ∧ y ≠ h) : Certified D G M := by
  apply (certify w sym loop metric geo).reorient metric
  intro x y e
  obtain ⟨edge,hx,hy⟩ := marked x y e
  exact Refinement.rim_direction w hx hy edge

end K33e.Wheel
