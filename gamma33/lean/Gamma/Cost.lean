import Gamma.Sum
import Gamma.Joint

/-!
# Theorem 14. The communication cost lower bound on Γ₃,₃

The metric and unit-price graph are defined in Gamma.Metric. The proof
of the normalized bound uses the expanded witness from Appendix D.
The final theorem refers only to the original protocol and input law.
-/
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery NCC41.Metric

/-- Both directions of each of the 27 edges contribute a single joint
entropy. Every finite set of sessions with endpoints in the 16-vertex
graph is allowed. Neither symmetry nor normalization is required. -/
theorem cost_lower_bound {Ω : Type} [Fintype Ω] {g : Diagram}
    {μ : Law Ω} {v : ℕ → Ω → ℕ} (run : Executes g μ v)
    (hs : ∀ i ∈ g.ids, g.src i < 16 ∧ g.dst i < 16)
    (hp : ∀ t < g.length, Link metric.edges (g.sender (g.dir t)) (g.receiver (g.dir t))) :
    (g.ids.map fun i => (metric.dist (g.src i) (g.dst i) : ℝ) * ent μ v (g.value i)).sum ≤
      (metric.edges.toList.map fun e =>
        ent μ v (see (PacketIO.edge e.1 e.2) (wire g))).sum := by
  refine (normalized.joint_execution valid positive (by rw [size]; decide) run hs hp).trans_eq ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [edge_one (.inl (Array.mem_toList_iff.mp he)),Nat.cast_one,one_mul]

#check cost_lower_bound
#print axioms cost_lower_bound


/-- Appendix D in the paper's normalization. The six pairs allow both
orientations and any number of sessions. Their individual entropies need
not be equal. -/
theorem cost_24 {Ω : Type} [Fintype Ω] {g : Diagram}
    {μ : Law Ω} {v : ℕ → Ω → ℕ} (run : Executes g μ v)
    (dem : ∀ i ∈ g.ids, Link metric.demands (g.src i) (g.dst i))
    (hp : ∀ t < g.length, Link metric.edges (g.sender (g.dir t)) (g.receiver (g.dir t)))
    (six : (g.ids.map fun i => ent μ v (g.value i)).sum = 6) :
    24 ≤ (metric.edges.toList.map fun e =>
      ent μ v (see (PacketIO.edge e.1 e.2) (wire g))).sum := by
  have hs : ∀ i ∈ g.ids, g.src i < 16 ∧ g.dst i < 16 := by
    intro i hi
    rcases dem i hi with d | d
    · obtain ⟨lt,h,_⟩ := (valid.demands_iff _ _).mp d
      exact ⟨lt.trans h,h⟩
    · obtain ⟨lt,h,_⟩ := (valid.demands_iff _ _).mp d
      exact ⟨h,lt.trans h⟩
  have price : (g.ids.map fun i => (metric.dist (g.src i) (g.dst i) : ℝ) *
      ent μ v (g.value i)) = g.ids.map (fun i => 4 * ent μ v (g.value i)) := by
    apply List.map_congr_left
    intro i hi
    rw [demand_four (dem i hi)]
    norm_num
  have scale (l : List ℕ) : (l.map fun i => 4 * ent μ v (g.value i)).sum =
      4 * (l.map fun i => ent μ v (g.value i)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  have bound := cost_lower_bound run hs hp
  rw [price,scale,six] at bound
  norm_num at bound
  exact bound

#check cost_24
#print axioms cost_24

end PaperTools.Net.Gamma
