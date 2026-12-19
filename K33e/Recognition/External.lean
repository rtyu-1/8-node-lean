import K33e.Recognition.Positive

/-!
# Linear-time recognition (Theorem 3)

The five external inputs are isolated here. In particular neither finite
obstructions for this specific property nor linear-time recognition of
coding advantage is assumed. The literature references and model conventions
are listed in the README.
-/
namespace K33e.Recognition

namespace External

/-- Robertson–Seymour, Graph Minors XX, in the sequence formulation. -/
axiom graphMinorTheorem : WellQuasiOrdered below

/-- The existence consequence of Zhang's planar counterexample, translated
to the protocol and fractional path-flow definitions of this project. -/
axiom planarWitness : ∃ P : Network, Planar P ∧ P.gain

/-- Excluding a fixed planar minor bounds treewidth. See Bodlaender
(1997), Theorem 5.3. -/
axiom excludedPlanar : ∀ P, Planar P → ∃ w, ∀ G, ¬ below P G → Narrow w G

/-- Fixed-width recognition in linear time on sparse graphs (Bodlaender,
1996), including its realization in the RAM and input convention used here. -/
axiom widthTests : WidthTests

/-- Testing a fixed minor on graphs of bounded treewidth, including the
RAM implementation. See Bodlaender (1997), discussion before Theorem 5.4. -/
axiom minorTests : MinorTests

end External

theorem finite_basis : ∃ F, Basis F :=
  finite_basis_of External.graphMinorTheorem

/-- Allow both the capacities and the sessions to vary. -/
theorem linear_time : LinearRecognition Network.gain :=
  linear_time_of External.graphMinorTheorem External.planarWitness External.excludedPlanar
    External.widthTests External.minorTests

/-- Fix any positive capacities, allowing the session list to vary. -/
theorem positive_time : PositiveRecognition :=
  positive_time_of linear_time

end K33e.Recognition
