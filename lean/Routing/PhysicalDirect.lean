import Routing.PhysicalDirectCode
import Routing.PathWeights

/-!
# Capacity in the unchanged-letter forwarding model

The reverse direction rounds all path rates in one block, then implements
the resulting integral pieces as a scheduled family of local sends.
The forward direction is stated using the finite price inequality on
the coding sites and allows any number of intermediate forwarding sites.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Flow

variable {V E : Type} [Fintype E] {S : Finset ℕ} {φ : ℕ → V} {base : Diagram}
    {a b : E → V} {r : ℕ → ℝ} {c : E → ℝ}

/-- The path-rate region is included in physical zero-error capacity.
This construction does not need the price inequality. -/
theorem PathRouted.achievable (h : PathRouted φ base a b r c)
    (place : Placement S φ base) : Physical.Achievable S φ base a b r c := by
  refine ⟨place,?_⟩
  intro δ pos
  obtain ⟨N,m,paths,hn,walks,limit,approx⟩ := h.approx δ pos
  refine ⟨Physical.Split.net base m,N,Physical.Split.size m,Physical.Split.width base m,
    Physical.Split.letter base m,fun t => paths (Physical.Split.idx base E t).1
      (Physical.Split.idx base E t).2,rfl,rfl,rfl,Physical.Split.location base m place,
    hn,Physical.Split.size_pos m,Physical.Split.protocol base m,
    Physical.Split.plan base m paths walks limit,?_⟩
  intro i hi
  rw [Physical.Split.size_sum]
  exact approx i hi

theorem Physical.capacity [Fintype V] (est : Estimate S) (place : Placement S φ base)
    (hr : ∀ i ∈ base.ids, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Physical.Achievable S φ base a b r c ↔ PathRouted φ base a b r c :=
  ⟨fun code => (routed_paths_iff hr hc).mp (code.routed est hr hc),
    fun paths => paths.achievable place⟩

#print axioms PathRouted.achievable
#print axioms Physical.capacity
end PaperTools.Flow
