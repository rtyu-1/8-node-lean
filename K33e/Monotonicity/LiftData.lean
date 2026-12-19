import K33e.Protocol.Replay
import K33e.Routing.Limit

/-! A walk carries its successive edge IDs and receivers. The last index
counts traversals of each physical edge, irrespective of direction. -/
noncomputable section
namespace K33e.Lift
open LP Protocol Cost
open scoped Classical
variable {E F V U I : Type}

def unit (f : F) : F → ℝ := fun a => if f = a then 1 else 0

inductive Trace (fs : List F) (out : F → U × U) :
    U → U → List (F × U) → (F → ℝ) → Prop where
  | stay (x) : Trace fs out x x [] (fun _ => 0)
  | step {x y z f p m} (hf : f ∈ fs) (hop : Hop out f x y)
      (tail : Trace fs out y z p m) :
      Trace fs out x z ((f,y) :: p) (fun a => unit f a + m a)

/-- For every physical edge of the minor we can replay a transmission in
either direction with the same number of uses of each host edge. -/
structure Plan (es : List E) (ends : E → V × V) (fs : List F) (out : F → U × U)
    (place : V → U) (M : E → F → ℝ) : Prop where
  nonneg : ∀ e ∈ es, ∀ a, 0 ≤ M e a
  route : ∀ e ∈ es, ∀ x y, Hop ends e x y →
    ∃ p, Trace fs out (place x) (place y) p (M e)

def capacities (es : List E) (M : E → F → ℝ) (cap : E → ℝ) (a : F) :=
  bill es (fun e => M e a) cap

end K33e.Lift
