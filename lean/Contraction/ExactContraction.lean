import Contraction.PhysicalLower
import Contraction.Theorems

/-!
# Contraction with finite zero-error bounds on undirected children

The only external theorem used to pass from small error to zero error
is the same unpriced capacity inclusion as in the eight-site induction.
An operation supplies a cost inequality on finite, pointwise correct
child protocols. It need not supply a bound on simulated traces, codes
with errors, limiting rates, or the distribution of the parent protocol.
-/

noncomputable section
namespace PaperTools.ZeroError
open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing Feedback Net

/-- Feasible local operations of Theorem 11. Price and coefficient
nonnegativity are among the ordinary feasibility conditions. -/
def Valid (g : Diagram) (op : Op) : Prop :=
  Permitted (frame g) op ∧ match op with
    | .separate .. => True
    | .contract _ a _ _ => Geometry g a ∧ PhysicalLower g a

end PaperTools.ZeroError
