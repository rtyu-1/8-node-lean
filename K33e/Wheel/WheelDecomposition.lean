import K33e.Wheel.WheelPeel
import K33e.Wheel.WheelProjection
import K33e.Wheel.WheelPullback

/-! A direct finite decomposition of an arbitrary intrinsic wheel metric.
We first add antipodal samples, then separate the excess of each pair of
spokes over the half-perimeter. Peeling successive positive excursions
removes K₂,₃ terms. A finite threshold expansion supplies the remaining
cuts. This argument permits zero rim lengths and zero spoke lengths. -/

namespace K33e.Wheel

variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V}
  {D : V → V → ℝ}

theorem pure_expansion (w : WheelOrder G h k r) (metric : Protection.Metric D)
    (geo : Intrinsic D G) :
    ∃ ts : List (Term V ℝ), (∀ z ∈ ts, PureTerm h z) ∧ D = sumDist ts := by
  obtain ⟨m,t,p,c⟩ := w.coordinates metric geo
  let vs := (List.range k).map r
  have rim (x : V) (hx : x ∈ vs) : x ≠ h := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact w.outside (List.mem_range.mp hi)
  have cover (x : V) (hx : x ≠ h) : x ∈ vs := by
    obtain ⟨i,hi,he⟩ := (w.cover x).resolve_left hx
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩
  have pos (x : V) (_ : x ∈ vs) : 0 ≤ p x := by
    rw [c.radius]
    exact metric.nonneg x h
  obtain ⟨P⟩ := Profile.projection vs c.nonneg (fun x hx => c.bounds x (rim x hx)) pos
    (fun x hx y hy => c.lip x y (rim x hx) (rim y hy))
  exact P.pullback (Profile.decompose P.good P.pos) cover metric c.radius c.dist

end K33e.Wheel
