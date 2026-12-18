import Simulation.Replay
import Simulation.Selection

/-!
# Backward selection for a finite causal sequence

The successful set at a later step is the continuation event used when
choosing the preceding packet. All packets are therefore correct on a
common final set, rather than on separate high-probability events.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Diagram NCC41.Paper.Bound Filter

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : ℕ → Ω → ℕ}
  {a : Child ℝ} {K L : Bits}

private theorem full_cover (μ : Law Ω) (n : ℕ) (u : Ω → Ω) :
    cover μ n u (fun w => ∀ j, 0 < μ.p (w j)) = 1 := by
  apply Eq.trans _ (iid μ n).norm
  apply Finset.sum_congr rfl
  intro w _
  split
  · rfl
  · rename_i miss
    have out : ¬∀ j, 0 < μ.p (w j) := fun hw => miss ⟨w,hw,rfl⟩
    obtain ⟨j,hj⟩ := not_forall.mp out
    have hzero : μ.p (w j) = 0 := le_antisymm (le_of_not_gt hj) (μ.nonneg _)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hzero).symm

private theorem prefix_simulation (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e) (k : ℕ) (hk : k ≤ g.length) :
    ∀ᶠ n : ℕ in atTop, ∀ S : (Fin n → Ω) → Prop, ∃ T : (Fin n → Ω) → Prop,
      (∀ w, T w → S w) ∧
      cover μ n (past g v a L k) S - e ≤ cover μ n (past g v a L 0) T ∧
      ∀ t < k, Packet
        (localObs g v a K L t (a.block (node (g.sender (g.dir t)))))
        (localObs g v a K L t (a.block (node (g.receiver (g.dir t)))))
        (sym g v a t) T ((n:ℝ) * (price g μ v a K L t + d)) := by
  induction k generalizing e with
  | zero =>
    exact Eventually.of_forall fun _ S =>
      ⟨S,fun _ h => h,sub_le_self _ he.le,fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ k ih =>
    have hhalf := half_pos he
    have prev := ih (e / 2) hhalf (Nat.le_of_lt hk)
    have last := select_packet μ _ _ _ _ _ _ d (e / 2)
      (stage run geo ordered k hk) hd hhalf
    apply (prev.and last).mono
    rintro n ⟨old,add⟩ S
    obtain ⟨U,sub,tailCost,packet⟩ := add S
    obtain ⟨T,sub',firstCost,packets⟩ := old U
    refine ⟨T,fun w h => sub w (sub' w h),?_,?_⟩
    · linarith only [tailCost, firstCost]
    · intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
      · obtain ⟨B,pos,size,enc,dec,good⟩ := packet
        exact ⟨B,pos,size,enc,dec,fun w hw => good w (sub' w hw)⟩
      · exact packets t h

/-- The simulated messages all succeed on inputs of strictly positive
probability, and their initial-history projection covers mass at least
one minus the chosen tolerance. -/
theorem sequence_simulation (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ S : (Fin n → Ω) → Prop,
      (∀ b, S b → ∀ j, 0 < μ.p (b j)) ∧
      1 - e ≤ cover μ n (past g v a L 0) S ∧
      replay g v a K L S (price g μ v a K L) d := by
  apply (prefix_simulation run geo ordered d e hd he g.length le_rfl).mono
  intro n build
  obtain ⟨S,sub,mass,packets⟩ := build (fun b => ∀ j, 0 < μ.p (b j))
  rw [full_cover] at mass
  exact ⟨S,sub,mass,packets⟩

#print axioms sequence_simulation
end PaperTools.Feedback
