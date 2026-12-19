import K33e.Routing.Limit
import K33e.Information.CommunicationCost

/-! Routing on a connected graph with feasible weights for every edge price. -/
namespace K33e.Cost
open Protocol LP

variable {I E V : Type} {sessions : List I} {edges : List E} {ends : E → V × V}
    {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}

/-- It suffices to construct the weighted sets on each shortest-path
pseudometric. No LP, entropy, decoder or limiting hypothesis is needed. -/
def Geometric (edges : List E) (ends : E → V × V) : Prop :=
  ∀ price : E → ℝ, nonneg edges price →
    let d := dist edges ends price
    ∃ (k : ℝ) (r : Protection.Rows ℝ V), (∀ h ∈ r, 0 ≤ h.1) ∧
      (∀ xs : List V, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ Protection.value k r xs) ∧
      ∀ x y, edgeGraph edges ends x y → x ≠ y → Protection.Tight d k r x y

theorem Geometric.certified (g : Geometric edges ends)
    (conn : LP.Connected edges ends) (nodes : List V)
    (nd : nodes.Nodup) (all : ∀ v, v ∈ nodes) : Certified edges ends := by
  intro p hp
  obtain ⟨k,r,pos,diam,tight⟩ := g p hp
  exact Transcript.priceBound (Entropy.from_diameter nodes nd all (metric conn hp) pos diam tight) all

theorem geometric_routing (run : Achievable sessions edges ends src dst rate cap)
    (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (nodes : List V) (unique : nodes.Nodup) (all : ∀ v, v ∈ nodes)
    (g : Geometric edges ends) :
    path_feasible sessions edges (fun i => routes edges ends (src i) (dst i))
      usesEdge rate cap :=
  routing run conn nd (g.certified conn nodes unique all)

end K33e.Cost
