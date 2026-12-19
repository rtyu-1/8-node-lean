import K33e.Main
import K33e.Recognition.External
import K33e.Monotonicity.Factor
import K33e.Routing.Geometric
import K33e.Weights.Join

/-!
# Graph minors and coding advantage in undirected multiple-unicast networks

The region equality is `K33e.c26`. Its contrapositive below uses the same
definition of coding advantage as `K33e.minor_monotonicity`.
-/
namespace K33e
open LP
open scoped Classical

/-- Every graph admitting a coding advantage has a K₃,₃ minus one edge minor. -/
theorem necessary_minor {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V) (gain : AdmitsGain ends) :
    Minor J (fun x y => ∃ e, Hop ends e x y) := by
  by_contra free
  obtain ⟨I, fin, src, dst, rate, cap, _, _, run, fail⟩ := gain
  apply fail
  simpa only [one_mul] using (c26 ends src dst rate cap free).mp run

end K33e
