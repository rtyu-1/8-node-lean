import Contraction.Families
import Simulation.TwoCover

/-!
# Operational entry points for the contraction bound

The realizability theorem constructs ordinary finite machines for every
slack and every positive error tolerance. A zero-error child theorem
alone suffices in the geometric cases below. There is no appeal to a
zero-error equivalence for general networks.
-/
noncomputable section
namespace PaperTools.Operational
open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing Feedback

variable {g : Diagram} {a : Child ℝ} {K L : Bits}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

/-- Independent uniform inputs. The sender transmits an index and the
receiver runs its own decoder. Both rate and block error tolerances
may be arbitrarily small, with no dependence on a child lower bound. -/
theorem simulate_contraction (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (cross : ∀ i ∈ g.ids, K i ≠ L i → source g a i ≠ sink g a i)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ExecutableBlock g a (selected K L (g.data μ v).r) (price g μ v a K L) n d e :=
  (blocks run geo ordered cross d e hd he).mono fun _ b => b.executable geo

/-- A purely geometric condition. The cut lengths obey the edge budgets,
and a physical route attains each required terminal distance. -/
def CutMetric (g : Diagram) (a : Child ℝ) : Prop :=
  ∃ cs : List (ℝ × Bits), (∀ c ∈ cs, 0 ≤ c.1) ∧
    (∀ d ∈ a.dirs, cutWeight cs (orig g a d) (dest g a d) ≤ a.price d) ∧
    (∀ i ∈ g.ids, ∃ r, Route g a (source g a i) (sink g a i) r ∧
      r ≤ cutWeight cs (source g a i) (sink g a i))

theorem exact_packing (geo : Geometry g a) (lower : ExactLower g a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) (shape : (Reversible g a ∧ TwoCover g a) ∨ CutMetric g a) :
    CutPacking g a := by
  rcases shape with ⟨rev,cover⟩ | ⟨cs,nn,cap,paths⟩
  · exact two_cover_bound geo lower prices rev cover
  · refine ⟨cs,nn,?_,cap⟩
    intro i hi
    obtain ⟨r,route,bound⟩ := paths i hi
    exact (route_price geo lower hi route).trans bound

/-- Child lower bounds on actual codes, or independent algebraic
certificates. Each operation may use a different proof. -/
def ValidOp (base : Diagram) (op : Op) : Prop :=
  Permitted (frame base) op ∧ match op with
    | .separate .. => True
    | .contract _ b _ _ => Geometry base b ∧
        (ExecutableLower base b ∨
        (ExactLower base b ∧ ((Reversible base b ∧ TwoCover base b) ∨ CutMetric base b)) ∨
        SymbolLower base b ∨ CutPacking base b)

theorem accepted {op : Op} (h : ValidOp g op) : Allowed g op := by
  cases op with
  | separate => exact h
  | contract w b k l =>
    refine ⟨h.1,h.2.1,?_⟩
    rcases h.2.2 with vanishing | ⟨lower,shape⟩ | other
    · exact .inl (vanishing.vanishing h.2.1)
    · exact .inr (.inr (exact_packing h.2.1 lower h.1.2.1 shape))
    · exact .inr other

variable {edges : List (Link ℝ)} {ops : List Op}

theorem contraction_entropy
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, ValidOp g op)
    (matrix : Matching (frame g) edges ops)
    (protocol : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum :=
  Feedback.contraction_entropy network (fun _ h => accepted (opsOK _ h)) matrix protocol

theorem contraction_capacity {c : Link ℝ → ℝ} {r : ℕ → ℝ}
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, ValidOp g op)
    (matrix : Matching (frame g) edges ops)
    (nonneg : ∀ i ∈ g.ids, 0 ≤ r i)
    (rates : network.Rates c r) :
    bill g.ids (beta ops) r ≤ (edges.map fun e => e.price * c e).sum :=
  Feedback.contraction_capacity network (fun _ h => accepted (opsOK _ h)) matrix nonneg rates

variable {Θ : Type} [Fintype Θ]

theorem contraction_randomized (ν : Law Θ) (μ : Law Ω)
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, ValidOp g op)
    (matrix : Matching (frame g) edges ops)
    (s : Θ → ℕ → Ω → ℕ)
    (run : ∀ θ, Executes g μ (s θ))
    (fixed : ∀ i ∈ g.ids, ∀ θ φ x, agree (mixed s) (g.value i) (θ,x) (φ,x)) :
    bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed s) (g.value i)) ≤
      (edges.map fun e => e.price * ent (ν.prod μ) (mixed s)
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum :=
  Feedback.contraction_randomized ν μ network (fun _ h => accepted (opsOK _ h)) matrix s run fixed

#print axioms simulate_contraction
#print axioms exact_packing
#print axioms contraction_entropy
#print axioms contraction_capacity
#print axioms contraction_randomized
end PaperTools.Operational
