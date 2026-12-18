import Simulation.Sequence
import Simulation.Realize
import Simulation.Replay
import Entropy.Independence
import Simulation.BookSelection

/-! Turning the simulated input coverage into independent uniform source books. -/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Filter Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : ℕ → Ω → ℕ}
    {a : Child ℝ} {K L : Bits} {n : ℕ}

omit [Fintype Ω] in
private theorem matched (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (L : Bits)
    (S : (Fin n → Ω) → Prop) (w b : Fin n → Ω) (hb : S b)
    (eq : past g v a L 0 ∘ w = past g v a L 0 ∘ b) :
    matchesInputs g v L S (fun i => obs v (g.value i) ∘ w) := by
  refine ⟨b,hb,?_⟩
  intro i hi hL
  funext j
  have hv : past g v a L 0 (w j) = past g v a L 0 (b j) := congrFun eq j
  unfold past Innovation.globalState Innovation.context at hv
  rw [obs_eq,agree_join] at hv
  exact (obs_eq v _ _ _).mpr (Executes.collect_member v _ _ hi hL hv.2)

theorem error_le (ind : IndependentInputs g μ v)
    (a : Child ℝ) (L : Bits) (S : (Fin n → Ω) → Prop) (v₀ : ℕ → Fin n → Ω) :
    average (fun i => iid (marg μ (obs v (g.value i))) n)
      (error (matchesInputs g v L S)) g.ids v₀ ≤ 1 - cover μ n (past g v a L 0) S := by
  have loc : ∀ w b : ℕ → Fin n → Ω, (∀ i ∈ g.ids, w i = b i) →
      error (matchesInputs g v L S) w = error (matchesInputs g v L S) b := by
    intro w b h
    have eq : matchesInputs g v L S w ↔ matchesInputs g v L S b := by
      constructor
      · rintro ⟨x,sx,ids⟩
        exact ⟨x,sx,fun i hi k => (h i hi).symm.trans (ids i hi k)⟩
      · rintro ⟨x,sx,ids⟩
        exact ⟨x,sx,fun i hi k => (h i hi).trans (ids i hi k)⟩
    simp only [error,eq]
  rw [independent_words ind n v₀ _ loc, ← (iid μ n).norm, cover, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  split
  · rename_i hit
    obtain ⟨b,hb,eq⟩ := hit
    rw [error, if_pos (matched g v a L S w b hb eq), mul_zero, sub_self]
  · rw [sub_zero]
    apply mul_le_of_le_one_right ((iid μ n).nonneg w)
    unfold error
    split <;> norm_num

theorem selected_value (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (i : ℕ) (hi : i ∈ g.ids) :
    selected K L (g.data μ v).r i = if active K L i then ent μ v (g.value i) else 0 := by
  have ord := ordered i hi
  change ((bitVal (L i) : ℝ) - bitVal (K i)) * ent μ v (g.value i) = _
  unfold active
  cases hx : K i <;> cases hy : L i <;> simp_all [bitVal]

theorem sizes (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (d : ℝ) (hd : 0 < d) (D : ℕ → Finset (Fin n → Ω))
    (sz : ∀ i ∈ g.ids, if active K L i then
          (n:ℝ) * (entropy (marg μ (obs v (g.value i))) id - d) ≤ Real.log (D i).card / Real.log 2
          else (D i).card = 1) :
    ∀ i ∈ g.ids, (n:ℝ) * (selected K L (g.data μ v).r i - d) ≤ Real.log (D i).card / Real.log 2 := by
  intro i hi
  have size := sz i hi
  rw [selected_value ordered i hi]
  split
  · rename_i h
    rw [if_pos h,entropy_marg,entropy_obs] at size
    exact size
  · rename_i h
    rw [if_neg h] at size
    rw [size,Nat.cast_one,Real.log_one,zero_div]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

/-- Construct child codes on independent uniform message alphabets.
The source and transmission slack d and the block error e are separate. -/
theorem blocks (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (cross : ∀ i ∈ g.ids, K i ≠ L i → a.block (node (g.src i)) ≠ a.block (node (g.dst i)))
    (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Block g a (selected K L (g.data μ v).r) (price g μ v a K L) n d e := by
  let p := fun i => marg μ (obs v (g.value i))
  obtain ⟨δ,hδ,books⟩ := bookSelection p g.ids g.ids_unique (active K L) d e hd he
  apply (books.and (sequence_simulation run geo ordered d δ hd hδ)).mono
  rintro n ⟨book,S,support,prob,pack⟩
  let w₀ : ℕ → Fin n → Ω := fun _ _ => Classical.choice μ.nonempty
  have err := error_le run.independent a L S w₀
  have small : average (fun i => iid (p i) n)
      (error (matchesInputs g v L S)) g.ids w₀ ≤ δ :=
    err.trans (by linarith only [prob])
  obtain ⟨D,h,sz,bad⟩ := book w₀ _ (by intro w; unfold error; split <;> norm_num) small
  have fixed : ∀ i ∈ g.ids, active K L i = false → (D i).card = 1 := by
    intro i hi off
    simpa only [off,Bool.false_eq_true,if_false] using sz i hi
  obtain ⟨wires,tag,mem,load,trace⟩ := realize run geo ordered cross pack support D fixed
  exact ⟨_,inferInstance,D,h,w₀,_,wires,tag,mem,sizes ordered d hd D sz,load,trace,bad⟩

#print axioms blocks
end PaperTools.Feedback
