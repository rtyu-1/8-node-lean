import K33e.Decomposition.BlockTree
import K33e.Weights.AugmentJoin
import K33e.Weights.Unmarked
import K33e.Small.SmallMetric
import K33e.Small.Prism
import K33e.Wheel.WheelComplete

/-!
# From the terminal metric constructions to network coding

The induction, including all five-point exceptions, uses the actual
edge relation of the network, with a separate identity for each channel.
-/
namespace K33e

open Protection
variable {V E I : Type}

theorem terminal
    {G M : Graph V} {d : V → V → ℝ}
    (fin : Enumerated V) (sym : Undirected G) (loop : Loopless G) (und : Undirected M)
    (sub : ∀ ⦃x y⦄, M x y → G x y) (m : Metric d) (geo : Intrinsic d G)
    (pattern : MarkedLeaf G M) : Augmented d G M := by
  rcases pattern with small | ⟨size,none⟩ | ⟨h,k,r,w,safe⟩ | ⟨f,iso,tri|star⟩ | ⟨f,iso,matchEdges⟩
  · exact (Certified.small small m G M loop sub).augmented fin m geo
  · exact (Certified.unmarked size m none).augmented fin m geo
  · have outside : ∀ x y, M x y → x ≠ h := by
      intro x y e eq
      subst x
      rcases w.cover y with rfl | ⟨i,hi,rfl⟩
      · exact loop _ (sub e)
      · exact safe i hi e
    have protectedRim : Certified d G M :=
      Wheel.certify_marks w sym loop m geo
        (fun x y e => ⟨sub e, outside x y e, outside y x (und e)⟩)
    exact protectedRim.augmented fin m geo
  · exact (Certified.k4_triangle m G M f iso.surjective (fun x e => loop x (sub e)) tri).augmented fin m geo
  · exact (Certified.k4_star m G M f iso.surjective star).augmented fin m geo
  · exact prism_augmented m iso matchEdges sub

theorem twoConnected_price : CutVertex.Blocks := by
  intro U H d finite sym simple free bi m geo
  have half : Halves ℝ := fun x => ⟨x / 2, add_halves x⟩
  have cert : Augmented d H (fun _ _ => False) :=
    blockInduction Augmented
      (fun fin sym loop und => terminal fin sym loop und)
      (fun side s l _ sub ne md g =>
        side.augmented s l sub ne md half g)
      finite sym simple free bi m geo
  intro I A sessions src dst bits err es run
  exact cert.priceBound run

/-- On a finite undirected supply graph excluding K₃,₃ minus one
edge as a minor, vanishing-error unicast coding and simultaneous fractional
routing have the same rate region. Each edge and each session has one ID.
Distinct IDs can have identical endpoints. -/
theorem network_iff
    {edges : List E} {ends : E → V × V} {sessions : List I}
    {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}
    (enum : Enumerated V) (free : JFree (LP.edgeGraph edges ends))
    (nd : edges.Nodup) (unique : sessions.Nodup) :
    Cost.Achievable sessions edges ends src dst rate cap ↔
    LP.path_feasible sessions edges (fun i => LP.routes edges ends (src i) (dst i))
      LP.usesEdge rate cap :=
  Cost.general_iff (twoConnected_price) enum free nd unique

end K33e
