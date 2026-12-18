import Simulation.TransmissionCost
import Contraction.CutPacking
import Contraction.Projection

/-!
# Finite and asymptotic bounds for certified child contractions

A fixed construction is used for all finite block lengths. In particular,
its bits, weights and fractional matching matrix are not chosen from an
entropy table. Each child is certified by a polymatroidal lower bound or by a
packing of cuts. These are sufficient classes of certificates. We make
no claim that all operational lower bounds have such certificates.
-/
noncomputable section
namespace PaperTools

open NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive
open Pairing

variable {base g : Diagram} {a : Child ℝ} {edges : List (Link ℝ)} {ops : List Op}
  {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

theorem Pairing.SameGraph.geometry (s : SameGraph base g) (h : Geometry base a) :
    Geometry g a where
  unique := h.unique
  directions := by simpa only [s.arcs,s.sender,s.receiver] using h.directions
  boundary := by simpa only [s.sender,s.receiver] using h.boundary
  source := by simpa only [s.ids,s.sender,s.src] using h.source

theorem Pairing.SameGraph.packing (s : SameGraph base g) (h : CutPacking base a) :
    CutPacking g a := by
  simpa only [CutPacking,s.ids,s.src,s.dst,s.sender,s.receiver] using h

/-- Separations do not require a child. -/
def Certified (base : Diagram) : Op → Prop
  | .separate .. => True
  | .contract _ child _ _ =>
    Geometry base child ∧ (ShannonLower base child ∨ CutPacking base child)

structure Construction (base : Diagram) (edges : List (Link ℝ)) (ops : List Op) where
  permitted : ∀ op ∈ ops, Permitted (frame base) op
  children : ∀ op ∈ ops, Certified base op
  pairs : Matching (frame base) edges ops

theorem Certified.lift {op : Op} (h : Certified base op) (b : ℕ → ℝ) :
    Certified base (liftOp b op) := by
  cases op <;> exact h

theorem Certified.onExecution {op : Op} (h : Certified base op)
    (sg : SameGraph base g) (run : Executes g μ v)
    (legal : Permitted (frame base) op) :
    LocalBound (g.data μ v) op := by
  have ok := (sg.data μ v).permitted legal
  cases op with
  | separate _ _ _ _ => exact True.intro
  | contract w a K L =>
    obtain ⟨geo,lower | packing⟩ := h
    · exact shannon_bound sg run (sg.geometry geo) lower w K L ok
    · exact cutPacking_bound run (sg.geometry geo) (sg.packing packing) w K L ok

/-- Arbitrary independent finite messages, causal encoding and zero-error
decoding. The cost uses the joint entropy of both directions of each link. -/
theorem contraction (plan : Construction g edges ops) (run : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v (g.tape e.dirs g.events)).sum := by
  have sg : SameGraph g g := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have s := sg.data μ v
  obtain ⟨m⟩ := s.pairs plan.pairs
  exact combine run.schedule
    (fun op ho => s.permitted (plan.permitted op ho))
    (fun op ho => (plan.children op ho).onExecution sg run (plan.permitted op ho)) m

/-- One fixed scheme applies along the entire approximating family.
Negative scores are removed before using the message-rate lower bounds. -/
theorem contraction_rate (plan : Construction base edges ops)
    {c : Link ℝ → ℝ} {t : ℕ → ℝ}
    (prices : ∀ e ∈ edges, 0 ≤ e.price)
    (rates : ∀ i ∈ base.ids, 0 ≤ t i)
    (closure : Achievable base edges c t) :
    bill base.ids (beta ops) t ≤ capacityCost edges c := by
  apply rate prices rates _ closure
  apply positive_bound plan.permitted plan.pairs
  intro g sg Ω _ μ v run op ho
  exact ((plan.children op ho).lift (beta ops)).onExecution sg run
    (lift_permitted _ (plan.permitted op ho))

/-- The same bound using the actual sum of per-transmission bit costs
across both directions of each link. -/
theorem contraction_block_rates (plan : Construction base edges ops)
    {c : Link ℝ → ℝ} {t : ℕ → ℝ}
    (prices : ∀ e ∈ edges, 0 ≤ e.price)
    (rates : ∀ i ∈ base.ids, 0 ≤ t i)
    (closure : BlockRates base edges c t) :
    bill base.ids (beta ops) t ≤ capacityCost edges c :=
  contraction_rate plan prices rates closure.achievable

#print axioms contraction_block_rates
#print axioms contraction
#print axioms contraction_rate
end PaperTools
