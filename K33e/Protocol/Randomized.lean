import K33e.Protocol.Finite

/-!
# Public randomness

Condition on a finite independent public seed. All branches use the same
message sizes, transmission schedule and alphabets. The decoder error
budgets are averaged separately for each session, so there is no need for
one seed that simultaneously minimizes all session errors.
-/

noncomputable section

namespace K33e.Protocol

open K33e.Probability

variable {I V A : Type} {edge : V → V → Prop}
  {sessions : List I} {src dst : I → V}
  {bits err : I → ℝ} {es : List (Send V A ℝ)}

def Randomized (edge : V → V → Prop) (sessions : List I) (src dst : I → V)
    (bits err : I → ℝ) (es : List (Send V A ℝ)) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (D : Law C) (e : C → I → ℝ),
    (∀ c, Realized edge sessions src dst bits (e c) es) ∧
    ∀ i ∈ sessions, D.expect (fun c => e c i) ≤ err i

theorem Realized.randomized (run : Realized edge sessions src dst bits err es) :
    Randomized edge sessions src dst bits err es :=
  ⟨Unit, inferInstance, uniform Unit, fun _ => err, fun _ => run,
    fun i _ => ((uniform Unit).expect_const (err i)).le⟩

private theorem sizes (run : Realized edge sessions src dst bits err es)
    (i : I) (hi : i ∈ sessions) : 0 ≤ bits i ∧ 0 ≤ err i := by
  obtain ⟨_, _, D, _, _, _, _, _, _, _, _, dec⟩ := run
  obtain ⟨_, _, n, hn, hsize, _, _, _, _, bound⟩ := dec i hi
  rw [hsize]
  exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) Law.log_two_pos.le,
    (D.error_nonneg _).trans bound⟩

theorem Randomized.nonneg (run : Randomized edge sessions src dst bits err es)
    (i : I) (hi : i ∈ sessions) : 0 ≤ bits i ∧ 0 ≤ err i := by
  obtain ⟨C, fC, D, e, branches, avg⟩ := run
  constructor
  · rw [← D.expect_const (bits i), ← D.expect_const 0]
    exact D.expect_mono fun c => (sizes (branches c) i hi).1
  · refine le_trans ?_ (avg i hi)
    rw [← D.expect_const 0]
    exact D.expect_mono fun c => (sizes (branches c) i hi).2

end K33e.Protocol
