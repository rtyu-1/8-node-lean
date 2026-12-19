import K33e.Recognition.Program

/-!
# Correctness and linear time from fixed-parameter graph algorithms

The width tester is invoked only on graphs with at most w·n edges.
A minor tester is invoked only after the width tester has succeeded.
-/

namespace K33e.Recognition
open RAM

def Sparse (w : ℕ) (G : Network) := G.m ≤ w * G.n

def WidthTests : Prop :=
  ∀ w, ∃ p : Machine, Solves p (Sparse w) (Narrow w)

def MinorTests : Prop :=
  ∀ w H, ∃ p : Machine, Solves p (Narrow w) (below H)

def Checks (ps : List Machine) (w : ℕ) (F : List Network) : Prop :=
  ∀ G x, Valid G x → Narrow w G →
    ∃ b, (search x.materialize ps).1 = some b ∧ (b = true ↔ ∃ H ∈ F, below H G)

/-- Compile a fixed finite disjunction. No search for patterns takes place
when the resulting program is run. -/
theorem compile (available : MinorTests) (w : ℕ) (F : List Network) :
    ∃ ps, Checks ps w F := by
  induction F with
  | nil => exact ⟨[], fun _ _ _ _ => ⟨false, rfl, by simp⟩⟩
  | cons H F ih =>
    obtain ⟨p, hp⟩ := available w H
    obtain ⟨ps, rest⟩ := ih
    refine ⟨p :: ps, ?_⟩
    intro G x valid narrow
    obtain ⟨b, ran, spec⟩ := hp G x valid narrow
    cases b with
    | true =>
      exact ⟨true, by simp [search, ran], fun _ => ⟨H, by simp, spec.mp rfl⟩, fun _ => rfl⟩
    | false =>
      obtain ⟨a, tail, iff⟩ := rest G x valid narrow
      refine ⟨a, by simp [search, ran, tail], iff.trans ?_⟩
      have no : ¬ below H G := fun yes => Bool.false_ne_true (spec.mpr yes)
      simp [no]

/-- Both directions include termination. A timed-out computation cannot
witness either a positive or a negative answer. -/
def Decides (p : Program) (P : Network → Prop) : Prop :=
  ∀ G x, Valid G x → ∃ b, (p.run x).1 = some b ∧ (b = true ↔ P G)

theorem correct {F : List Network} {p : Program}
    (basis : Basis F) (wide : ∀ G, ¬ Narrow p.w G → G.gain)
    (test : Solves p.widthTest (Sparse p.w) (Narrow p.w))
    (searches : Checks p.tests p.w F) :
    Decides p Network.gain := by
  intro G x valid
  have scan : (overflow (2 * p.w * x.n) x.arcs).1 = true ↔ ¬ Sparse p.w G := by
    rw [(overflow_spec _ _).1, valid.size, valid.1, Nat.mul_assoc]
    simp [Sparse]
  by_cases dense : ¬ Sparse p.w G
  · have yes := wide G (fun h => dense h.edge_bound)
    exact ⟨true, by simp [Program.run, scan.mpr dense], iff_of_true rfl yes⟩
  have stop := mt scan.mp dense
  obtain ⟨b, result, spec⟩ := test G x valid (Classical.not_not.mp dense)
  cases b with
  | false =>
    have yes := wide G (fun h => Bool.false_ne_true (spec.mpr h))
    exact ⟨true, by simp [Program.run, stop, result], iff_of_true rfl yes⟩
  | true =>
    obtain ⟨a, ran, iff⟩ := searches G x valid (spec.mp rfl)
    exact ⟨a, by simp [Program.run, stop, result, ran], iff.trans (basis.detects G).symm⟩

/-- The finite patterns, finite deterministic program and constant are all
chosen before the input graph, its edge ordering or its size. -/
def LinearRecognition (P : Network → Prop) : Prop :=
  ∃ (F : List Network) (p : Program) (C : ℕ), Basis F ∧
    (∀ G, P G ↔ ∃ H ∈ F, below H G) ∧ Decides p P ∧
    (∀ x, (p.run x).2 ≤ C * (x.n + 1)) ∧
    (∀ x, 0 < x.n → (p.run x).2 ≤ C * x.n)

theorem linear_time_of (wqo : WellQuasiOrdered below)
    (witness : ∃ P, Planar P ∧ P.gain)
    (excluded : ∀ P, Planar P → ∃ w, ∀ G, ¬ below P G → Narrow w G)
    (width : WidthTests) (minor : MinorTests) :
    LinearRecognition Network.gain := by
  obtain ⟨F, basis⟩ := finite_basis_of wqo
  obtain ⟨w, wide⟩ := cutoff_of witness excluded
  obtain ⟨test, spec⟩ := width w
  obtain ⟨ps, checks⟩ := compile minor w F
  let p : Program := ⟨w, test, ps⟩
  obtain ⟨C, linear⟩ := p.linear
  refine ⟨F, p, max p.constant C, basis, basis.detects,
    correct basis wide spec checks, ?_, ?_⟩
  · exact fun x => (p.time x).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact fun x hx => (linear x hx).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end K33e.Recognition
