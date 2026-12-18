import Gamma.Instructions
namespace PaperTools.Net.Gamma
noncomputable section
set_option maxRecDepth 65536
set_option Elab.async false

theorem cancellation : Ray.test 80428994908499497327564 facts.rows (target metric) = true := by decide +kernel

theorem normalized : NormalBound metric := by
  apply checked (cuts := cuts) (ps := autos) (t := facts) (d := 80428994908499497327564) valid (le_of_eq size)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨cuts_ok,autos_ok⟩,facts_ok⟩,cancellation⟩

#print axioms normalized
end
end PaperTools.Net.Gamma
