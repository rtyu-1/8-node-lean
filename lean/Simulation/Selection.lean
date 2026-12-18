import Simulation.Witness

/-!
# One successful transition in a simulated block

The downstream test accepts if both copies of the simulated symbol match
a single successful extension of the current history. Restricting to
those extensions preserves almost all of the required probability mass.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Filter

variable {Ω : Type}

private theorem factors (u x : Ω → Ω) (h : ∀ i j, u i = u j → x i = x j) :
    ∃ g : Ω → Ω, g ∘ u = x := by
  refine ⟨fun i => if t : ∃ j, u j = i then x t.choose else i, ?_⟩
  funext i
  have t : ∃ j, u j = u i := ⟨i,rfl⟩
  simp only [Function.comp_apply,dif_pos t]
  exact h _ _ t.choose_spec

private theorem block_eq {u x : Ω → Ω} (h : ∀ i j, u i = u j → x i = x j)
    {n : ℕ} {a b : Fin n → Ω} (eq : u ∘ a = u ∘ b) : x ∘ a = x ∘ b :=
  funext fun i => h _ _ (congrFun eq i)

theorem select_packet [Fintype Ω] (μ : Law Ω) (u x z y next : Ω → Ω) (r d e : ℝ)
    (stage : Stage μ u x z y next r) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ S : (Fin n → Ω) → Prop,
      ∃ T : (Fin n → Ω) → Prop, (∀ a, T a → S a) ∧
        cover μ n next S - e ≤ cover μ n u T ∧ Packet x z y T ((n:ℝ)*(r+d)) := by
  letI : Nonempty Ω := by
    by_contra h
    letI : IsEmpty Ω := ⟨fun a => h ⟨a⟩⟩
    have eq := μ.norm
    simp at eq
  obtain ⟨xf,hx⟩ := factors u x stage.sender
  obtain ⟨zf,hz⟩ := factors u z stage.receiver
  have hm : residual μ (xf ∘ u) y = residual μ u y := by rw [hx,stage.markov]
  have hr : r = residual μ (zf ∘ u) y - residual μ (xf ∘ u) y := by rw [hx,hz,stage.rate]
  apply (feedback μ u xf zf y r d e stage.nonneg hd he hm hr).mono
  rintro n ⟨B,hB,bits,sim⟩ S
  let admissible (v b c : Fin n → Ω) := ∃ a, S a ∧ v = u ∘ a ∧ b = y ∘ a ∧ c = y ∘ a
  let f (v b c : Fin n → Ω) : ℝ := if admissible v b c then 1 else 0
  obtain ⟨enc,dec,success⟩ := sim f (by
    intro v b c
    unfold f
    split <;> simp)
  let T (a : Fin n → Ω) :=
    S a ∧ (enc (x ∘ a)).2 = y ∘ a ∧ dec (z ∘ a) (enc (x ∘ a)).1 = y ∘ a
  refine ⟨T,fun _ ht => ht.1,?_,B,hB,bits,enc,dec,fun _ ht => ht.2⟩
  have start : cover μ n next S =
      ∑ w, (iid μ n).p w * f (u ∘ w) (y ∘ w) (y ∘ w) := by
    apply Finset.sum_congr rfl
    intro w _
    have reduce : (∃ a, S a ∧ next ∘ w = next ∘ a) ↔ admissible (u ∘ w) (y ∘ w) (y ∘ w) := by
      constructor
      · rintro ⟨a,ha,eq⟩
        have both (i : Fin n) := (stage.progression (w i) (a i)).mp (congrFun eq i)
        have same : y ∘ w = y ∘ a := funext fun i => (both i).2
        exact ⟨a,ha,funext fun i => (both i).1,same,same⟩
      · rintro ⟨a,ha,hs,hy,_⟩
        exact ⟨a,ha,funext fun i =>
          (stage.progression _ _).mpr ⟨congrFun hs i,congrFun hy i⟩⟩
    unfold f
    by_cases yes : admissible (u ∘ w) (y ∘ w) (y ∘ w)
    · rw [if_pos (reduce.mpr yes),if_pos yes,mul_one]
    · rw [if_neg (mt reduce.mp yes),if_neg yes,mul_zero]
  rw [start]
  apply success.trans
  apply Finset.sum_le_sum
  intro w _
  have ex : xf ∘ u ∘ w = x ∘ w := by rw [← Function.comp_assoc,hx]
  have ez : zf ∘ u ∘ w = z ∘ w := by rw [← Function.comp_assoc,hz]
  rw [ex,ez]
  unfold f
  split
  · rename_i good
    obtain ⟨a,ha,hu,hs,hr'⟩ := good
    rw [block_eq stage.sender hu] at hs hr'
    rw [block_eq stage.receiver hu] at hr'
    have hit : ∃ a, T a ∧ u ∘ w = u ∘ a := ⟨a,⟨ha,hs,hr'⟩,hu⟩
    rw [if_pos hit,mul_one]
  · rw [mul_zero]
    split
    · exact (iid μ n).nonneg _
    · exact le_rfl

#print axioms select_packet
end PaperTools.Feedback
