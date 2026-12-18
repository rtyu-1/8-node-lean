import Entropy.Shannon

/-!
# Exact finite thresholds for feedback simulation

Given finitely many cut points in [0,1], put each interval's length on
its right endpoint. Adding the endpoints in decreasing order makes
the mass of every prefix telescope. No approximation or countable seed
space is used. Pairing the threshold with an independent uniform symbol
gives the exact acceptance weights used by a finite rejection sampler.
-/

noncomputable section

namespace PaperTools.Feedback

private theorem quadrature (s : Finset ℝ) (b : ℝ) (hb : 0 ≤ b)
    (bounds : ∀ x ∈ s, 0 ≤ x ∧ x ≤ b) :
    ∃ (T : Type) (_ : Fintype T) (p u : T → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = b ∧ (∀ i, 0 < u i ∧ u i ≤ b) ∧
      ∀ x ∈ s, (∑ i, if u i ≤ x then p i else 0) = x := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases hb.eq_or_lt with heq | hpos
    · refine ⟨Empty, inferInstance, fun _ => 0, fun _ => 1, fun _ => le_rfl, ?_, (fun i => nomatch i), ?_⟩
      · simp [← heq]
      intro x hx
      have h := bounds x hx
      have : x = 0 := le_antisymm (h.2.trans_eq heq.symm) h.1
      simp [this]
    by_cases ne : s.Nonempty
    · let a := s.max' ne
      have ha : a ∈ s := s.max'_mem ne
      have top : ∀ x ∈ s, x ≤ a := fun x hx => Finset.le_max' s x hx
      have bound := bounds a ha
      obtain ⟨T,inst,p,u,hp,sum_p,hu,cdf⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        a bound.1 (fun x hx =>
          let hs := Finset.mem_of_mem_erase hx
          ⟨(bounds x hs).1, top x hs⟩)
      let q : Option T → ℝ := fun i => i.elim (b - a) p
      let v : Option T → ℝ := fun i => i.elim b u
      refine ⟨Option T, inferInstance, q, v, ?_, ?_, ?_, ?_⟩
      · rintro (_ | i)
        · exact sub_nonneg.mpr bound.2
        · exact hp i
      · rw [Fintype.sum_option]
        change b - a + ∑ i, p i = b
        rw [sum_p, sub_add_cancel]
      · rintro (_ | i)
        · exact ⟨hpos,le_rfl⟩
        · exact ⟨(hu i).1,(hu i).2.trans bound.2⟩
      intro x hx
      rw [Fintype.sum_option]
      change (if b ≤ x then b - a else 0) + (∑ i, if u i ≤ x then p i else 0) = x
      have hnew : (if b ≤ x then b - a else 0) = 0 := by
        split
        · rename_i h
          exact sub_eq_zero.mpr (le_antisymm (h.trans (top x hx)) bound.2)
        · rfl
      rw [hnew, zero_add]
      by_cases hxa : x = a
      · subst x
        simpa only [if_pos (hu _).2] using sum_p
      exact cdf x (Finset.mem_erase.mpr ⟨hxa,hx⟩)
    · refine ⟨Unit, inferInstance, fun _ => b, fun _ => b,
        fun _ => hb, ?_, fun _ => ⟨hpos, le_rfl⟩, ?_⟩
      · simp
      exact fun x hx => (ne ⟨x,hx⟩).elim

/-- Exact threshold samples at arbitrary finitely many probabilities. -/
theorem threshold (s : Finset ℝ) (bounds : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    ∃ (T : Type) (_ : Fintype T) (μ : Law T) (u : T → ℝ),
      (∀ i, 0 < u i ∧ u i ≤ 1) ∧
      ∀ x ∈ s, (∑ i, if u i ≤ x then μ.p i else 0) = x := by
  obtain ⟨T,inst,p,u,hp,norm,hu,cdf⟩ := quadrature s 1 zero_le_one bounds
  exact ⟨T,inst,⟨p,hp,norm⟩,u,hu,cdf⟩

/-- One random tape carrying an independent uniform proposal and threshold. -/
theorem pair_threshold (Y : Type) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ℝ) (bounds : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    ∃ (T : Type) (_ : Fintype T) (μ : Law T) (y : T → Y) (u : T → ℝ),
      (∀ i, 0 < u i ∧ u i ≤ 1) ∧
      ∀ a : Y, ∀ x ∈ s,
        (∑ i, if y i = a ∧ u i ≤ x then μ.p i else 0) = x / (Fintype.card Y : ℝ) := by
  obtain ⟨T,inst,ν,v,hv,cdf⟩ := threshold s bounds
  let c := (Fintype.card Y : ℝ)
  have hc : 0 < c := by unfold c; exact_mod_cast Fintype.card_pos
  let p : T × Y → ℝ := fun i => ν.p i.1 * c⁻¹
  have norm : (∑ i, p i) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [p, ← Finset.sum_mul, ν.norm, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  let μ : Law (T × Y) := ⟨p,fun i => mul_nonneg (ν.nonneg _) (inv_nonneg.mpr hc.le),norm⟩
  refine ⟨T × Y, inferInstance, μ, Prod.snd, fun i => v i.1, fun i => hv _, ?_⟩
  intro a x hx
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, (if v i ≤ x then ν.p i else 0) * c⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : v i ≤ x <;> simp [μ, p, h]
    _ = _ := by rw [← Finset.sum_mul, cdf x hx, div_eq_mul_inv]

#print axioms threshold
#print axioms pair_threshold

end PaperTools.Feedback

end
