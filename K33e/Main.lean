import K33e.Network
import K33e.Protocol.GeneralSeed

/-!
# Coding and fractional routing on graphs excluding K₃,₃ minus an edge

The seed law may be defined on any probability space. The top-level
formulation indexes sessions and physical edges by finite types, so
parallel channels and distinct demands with shared endpoints keep their
individual identities without extra uniqueness hypotheses.
-/

namespace K33e

variable {V E I : Type}

/-- Explicit list version for networks given by their edge and demand IDs. -/
theorem seeded_network_iff
    {edges : List E} {ends : E → V × V} {sessions : List I}
    {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}
    (enum : Enumerated V) (free : JFree (LP.edgeGraph edges ends))
    (nd : edges.Nodup) (unique : sessions.Nodup) :
    Cost.SeededAchievable sessions edges ends src dst rate cap ↔
    LP.path_feasible sessions edges (fun i => LP.routes edges ends (src i) (dst i))
      LP.usesEdge rate cap :=
  Cost.seeded_iff.trans (network_iff enum free nd unique)

/-- For a finite undirected network, excluding the J minor suffices for
vanishing-error coding to have exactly the fractional routing region.
Both directions use the same aggregate capacity for each physical edge. -/
theorem c26 [Fintype V] [Fintype E] [Fintype I]
    (ends : E → V × V) (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ)
    (free : JFree (fun x y => ∃ e, LP.Hop ends e x y)) :
    let edges : List E := Finset.univ.toList
    let sessions : List I := Finset.univ.toList
    Cost.SeededAchievable sessions edges ends src dst rate cap ↔
    LP.path_feasible sessions edges (fun i => LP.routes edges ends (src i) (dst i))
      LP.usesEdge rate cap := by
  have enum : Enumerated V := ⟨Finset.univ.toList, by simp⟩
  have eq : LP.edgeGraph Finset.univ.toList ends =
      (fun x y => ∃ e, LP.Hop ends e x y) := by
    funext x y
    simp [LP.edgeGraph]
  exact seeded_network_iff enum (eq.symm ▸ free) (Finset.nodup_toList _)
    (Finset.nodup_toList _)

end K33e
