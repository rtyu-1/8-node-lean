import Records
import Entropy.Mixture
import Contraction.Undirected
import Entropy.PrincipalCode

/-! # Both tools with explicit hypotheses on child cost bounds

The child lower bound in this entry point charges the ordinary entropy of
every transmitted symbol. Conditional increments are handled internally.
A fractional cut packing is also accepted directly.
-/

noncomputable section
namespace PaperTools

open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing

variable {g : Diagram} {edges : List (Link ℝ)} {ops : List Op}

def Admissible (base : Diagram) (op : Op) : Prop :=
  Permitted (frame base) op ∧ match op with
    | .separate .. => True
    | .contract _ a _ _ => Geometry base a ∧ (SymbolLower base a ∨ CutPacking base a)

theorem admissible_iff {op : Op} :
    Admissible g op ↔ Permitted (frame g) op ∧ Certified g op := by
  cases op with
  | separate => rfl
  | contract w a K L =>
    constructor
    · rintro ⟨ok,geo,lo | pack⟩
      · exact ⟨ok,geo,Or.inl (lo.shannon geo ok.2.1)⟩
      · exact ⟨ok,geo,Or.inr pack⟩
    · rintro ⟨ok,geo,lo | pack⟩
      · exact ⟨ok,geo,Or.inl (lo.symbol ok.2.1)⟩
      · exact ⟨ok,geo,Or.inr pack⟩

def assemble (opsOK : ∀ op ∈ ops, Admissible g op)
    (matrix : Matching (frame g) edges ops) : Construction g edges ops :=
  ⟨fun op h => (admissible_iff.mp (opsOK op h)).1,
   fun op h => (admissible_iff.mp (opsOK op h)).2, matrix⟩

theorem contraction_entropy {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Admissible g op)
    (matrix : Matching (frame g) edges ops)
    (protocol : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum :=
  network.entropy_bound (assemble opsOK matrix) protocol

theorem contraction_capacity {c : Link ℝ → ℝ} {r : ℕ → ℝ}
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Admissible g op)
    (matrix : Matching (frame g) edges ops)
    (nonneg : ∀ i ∈ g.ids, 0 ≤ r i)
    (rates : network.Rates c r) :
    bill g.ids (beta ops) r ≤ (edges.map fun e => e.price * c e).sum :=
  network.rate_bound (assemble opsOK matrix) nonneg rates

#print axioms admissible_iff
#print axioms assemble
#print axioms contraction_entropy
#print axioms contraction_capacity
end PaperTools
