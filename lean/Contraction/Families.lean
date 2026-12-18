import Contraction.Tools
import Contraction.Operational
import Simulation.Upgrade

/-!
# Contraction with heterogeneous child bounds

The justification for a contracted graph is chosen separately at each
operation. An operational bound for vanishing block error, a bound on
symbol entropies valid for all polymatroidal codes, and a packing of
cuts all give the same local inequality. One fixed fractional matching
combines the resulting inequalities at every block length.
-/

noncomputable section
namespace PaperTools.Feedback

open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing

variable {base g : Diagram} {edges : List (Link ℝ)} {ops : List Op} {op : Op}

/-- Every contraction has its own choice of child theorem. A separation
requires only the disconnection and weight conditions in Permitted. -/
def Allowed (base : Diagram) (op : Op) : Prop :=
  Permitted (frame base) op ∧ match op with
    | .separate .. => True
    | .contract _ a _ _ => Geometry base a ∧
        (VanishingLower base a ∨ SymbolLower base a ∨ CutPacking base a)

/-- All constructions using only symbol inequalities or cuts still apply. -/
theorem Allowed.of_admissible (h : Admissible base op) : Allowed base op := by
  cases op with
  | separate => exact h
  | contract w a K L => exact ⟨h.1,h.2.1,Or.inr h.2.2⟩

/-- Revealing a negatively scoring message everywhere changes no child
graph or choice of lower bound. -/
theorem Allowed.lift (h : Allowed base op) (b : ℕ → ℝ) :
    Allowed base (liftOp b op) := by
  refine ⟨lift_permitted _ h.1,?_⟩
  cases op <;> exact h.2

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

theorem Allowed.onExecution (h : Allowed base op)
    (sg : SameGraph base g) (run : Executes g μ v) :
    LocalBound (g.data μ v) op := by
  have ok := (sg.data μ v).permitted h.1
  cases op with
  | separate => exact True.intro
  | contract w a K L =>
    obtain ⟨geo,lower | symbol | packing⟩ := h.2
    · exact upgrade sg run (sg.geometry geo) lower w K L ok
    · exact shannon_bound sg run (sg.geometry geo) (symbol.shannon geo ok.2.1) w K L ok
    · exact cutPacking_bound run (sg.geometry geo) (sg.packing packing) w K L ok

/-- One common matching pays for all operations, even when the reasons
for their local bounds differ. -/
theorem contraction_entropy
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Allowed g op)
    (matrix : Matching (frame g) edges ops)
    (protocol : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum := by
  have sg : SameGraph g g := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have s := sg.data μ v
  obtain ⟨m⟩ := s.pairs matrix
  apply le_trans (combine protocol.schedule
    (fun o ho => s.permitted (opsOK o ho).1)
    (fun o ho => (opsOK o ho).onExecution sg protocol) m)
  apply le_of_eq
  change (edges.map fun e => e.price * ent μ v (g.tape e.dirs g.events)).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [network.joint_tape g he]

/-- This closure uses the sum of the individual transmission alphabet
costs in both directions, with one capacity for each physical edge. -/
theorem contraction_capacity {c : Link ℝ → ℝ} {r : ℕ → ℝ}
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Allowed g op)
    (matrix : Matching (frame g) edges ops)
    (nonneg : ∀ i ∈ g.ids, 0 ≤ r i)
    (rates : network.Rates c r) :
    bill g.ids (beta ops) r ≤ (edges.map fun e => e.price * c e).sum := by
  apply rate network.prices nonneg _ (network.rates_iff.mp rates).achievable
  apply positive_bound (fun o ho => (opsOK o ho).1) matrix
  intro g' sg Ω _ p x run o ho
  exact ((opsOK o ho).lift (beta ops)).onExecution sg run

variable {Θ : Type} [Fintype Θ]

private theorem mix_cost (ν : Law Θ) (μ : Law Ω) (s : Θ → ℕ → Ω → ℕ)
    (tape : Link ℝ → Mask) (es : List (Link ℝ)) (pos : ∀ e ∈ es, 0 ≤ e.price) :
    (∑ θ, ν.p θ * (es.map fun e => e.price * ent μ (s θ) (tape e)).sum) ≤
      (es.map fun e => e.price * ent (ν.prod μ) (mixed s) (tape e)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    apply add_le_add _ (ih (fun x hx => pos x (List.mem_cons_of_mem _ hx)))
    apply le_trans _ (mul_le_mul_of_nonneg_left (ent_mixture ν μ s (tape e))
      (pos e List.mem_cons_self))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro θ _
    exact (mul_left_comm _ _ _).le

/-- The finite entropy bound also holds with private or shared finite
random tapes independent of the messages. Each fixed seed gives a
deterministic execution. The receiver need not be given the seed. -/
theorem contraction_randomized (ν : Law Θ) (μ : Law Ω)
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Allowed g op)
    (matrix : Matching (frame g) edges ops)
    (s : Θ → ℕ → Ω → ℕ)
    (run : ∀ θ, Executes g μ (s θ))
    (fixed : ∀ i ∈ g.ids, ∀ θ φ x, agree (mixed s) (g.value i) (θ,x) (φ,x)) :
    bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed s) (g.value i)) ≤
      (edges.map fun e => e.price * ent (ν.prod μ) (mixed s)
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum := by
  let tape := fun e => join (g.tape [network.forward e] g.events)
    (g.tape [network.backward e] g.events)
  let cost := bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed s) (g.value i))
  have stable (θ : Θ) : cost = bill g.ids (beta ops)
      (fun i => ent μ (s θ) (g.value i)) := by
    unfold cost bill
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    dsimp only
    rw [ent_fixed ν μ s _ (fixed i hi) θ]
  have mean : cost = ∑ θ, ν.p θ * cost := by rw [← Finset.sum_mul,ν.norm,one_mul]
  apply le_trans _ (mix_cost ν μ s tape edges network.prices)
  apply le_trans mean.le
  apply Finset.sum_le_sum
  intro θ _
  rw [stable θ]
  exact mul_le_mul_of_nonneg_left (contraction_entropy network opsOK matrix (run θ)) (ν.nonneg θ)

#print axioms Allowed.of_admissible
#print axioms Allowed.lift
#print axioms Allowed.onExecution
#print axioms contraction_entropy
#print axioms contraction_capacity
#print axioms contraction_randomized

end PaperTools.Feedback
end
