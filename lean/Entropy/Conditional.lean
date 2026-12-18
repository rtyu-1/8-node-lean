import Entropy.Shannon

/-!
# Finite conditional laws and equality under refinement

No enumeration of the conditioning alphabet is required. A null
conditioning fiber is assigned a point mass. Pointwise likelihood
identities are asserted on the support of the original probability law.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Feedback

variable {Ω X Y Z : Type} [Fintype Ω] (μ : Law Ω) (x : Ω → X)

def fiber (a : X) : ℝ := ∑ i, if a = x i then μ.p i else 0

theorem fiber_at (w : Ω) : fiber μ x (x w) = mass μ (same x) w := by
  simp only [fiber,mass,same]

theorem fiber_nonneg (a : X) : 0 ≤ fiber μ x a := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact μ.nonneg i
  · exact le_rfl

theorem fiber_pos {w : Ω} (hw : 0 < μ.p w) : 0 < fiber μ x (x w) := by
  rw [fiber_at]
  exact mass_pos μ (same_equivalence x) hw

variable [Fintype Y] (y : Ω → Y)

theorem fiber_total (a : X) :
    (∑ b, fiber μ (fun w => (x w,y w)) (a,b)) = fiber μ x a := by
  unfold fiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a = x i <;> simp [h]

variable [Nonempty Y]

/-- Conditional law of y given x, with a point mass on null fibers. -/
def kernel (a : X) : Law Y :=
  if ha : 0 < fiber μ x a then
    { p := fun b => fiber μ (fun w => (x w,y w)) (a,b) / fiber μ x a
      nonneg := fun b => div_nonneg (fiber_nonneg _ _ _) ha.le
      norm := by simp only [div_eq_mul_inv,← Finset.sum_mul,fiber_total,mul_inv_cancel₀ ha.ne'] }
  else
    { p := fun b => if b = Classical.arbitrary Y then 1 else 0
      nonneg := fun _ => by split <;> norm_num
      norm := by simp }

theorem kernel_at {w : Ω} (hw : 0 < μ.p w) :
    (kernel μ x y (x w)).p (y w) =
      mass μ (same (fun i => (x i,y i))) w / mass μ (same x) w := by
  unfold kernel
  rw [dif_pos (fiber_pos μ x hw)]
  exact congrArg₂ (· / ·) (fiber_at μ (fun i => (x i,y i)) w) (fiber_at μ x w)

theorem kernel_pos {w : Ω} (hw : 0 < μ.p w) : 0 < (kernel μ x y (x w)).p (y w) := by
  rw [kernel_at μ x y hw]
  exact div_pos (mass_pos μ (same_equivalence _) hw) (mass_pos μ (same_equivalence _) hw)

/-- Expected natural log conditional probability, in terms of entropy in bits. -/
theorem kernel_log :
    (∑ w, μ.p w * Real.log ((kernel μ x y (x w)).p (y w))) =
      (entropy μ x - entropy μ (fun w => (x w,y w))) * Real.log 2 := by
  unfold entropy H
  rw [← sub_div, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rcases (μ.nonneg w).eq_or_lt with hw | hw
  · simp [← hw]
  rw [kernel_at μ x y hw,Real.log_div
    (mass_pos μ (same_equivalence _) hw).ne' (mass_pos μ (same_equivalence _) hw).ne']
  ring

private theorem conditional_average (f : Ω → Y → ℝ)
    (localF : ∀ i j, x i = x j → f i = f j) (i : Ω) (hi : 0 < μ.p i) :
    (∑ b, (kernel μ x y (x i)).p b * f i b) =
      ∑ j, if x i = x j then μ.p j * f j (y j) / fiber μ x (x j) else 0 := by
  unfold kernel
  rw [dif_pos (fiber_pos μ x hi)]
  change (∑ b, fiber μ (fun w => (x w,y w)) (x i,b) / fiber μ x (x i) * f i b) = _
  simp only [fiber,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : x i = x j
  · simp [h,localF i j h,ite_mul]
    ring
  · simp [h]

/-- Disintegration for any finite test function constant on x-fibers
in its first argument. -/
theorem kernel_integrate_on (f : Ω → Y → ℝ)
    (localF : ∀ i j, x i = x j → f i = f j) :
    (∑ a, μ.p a * f a (y a)) =
      ∑ a, μ.p a * ∑ b, (kernel μ x y (x a)).p b * f a b := by
  symm
  calc
    _ = ∑ i, ∑ j, (if x j = x i then μ.p i else 0) *
        (μ.p j * f j (y j) / fiber μ x (x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (μ.nonneg i).eq_or_lt with hi | hi
      · simp [← hi]
      rw [conditional_average μ x y f localF i hi,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : x i = x j
      · rw [if_pos h,if_pos h.symm]
      · rw [if_neg h,if_neg (Ne.symm h),zero_mul,mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      change fiber μ x (x j) * _ = _
      rcases (μ.nonneg j).eq_or_lt with hj | hj
      · simp [← hj]
      exact mul_div_cancel₀ _ (fiber_pos μ x hj).ne'

theorem kernel_integrate (f : X → Y → ℝ) :
    (∑ a, μ.p a * f (x a) (y a)) =
      ∑ a, μ.p a * ∑ b, (kernel μ x y (x a)).p b * f (x a) b :=
  kernel_integrate_on μ x y (fun a => f (x a)) (fun _ _ h => congrArg f h)

variable (z : Ω → Z)

/-- The expected ratio of the coarse conditional law to the refined
conditional law is at most one. Missing support can make it smaller. -/
theorem kernel_ratio (sub : ∀ i j, z i = z j → x i = x j) :
    (∑ i, μ.p i * ((kernel μ x y (x i)).p (y i) /
      (kernel μ z y (z i)).p (y i))) ≤ 1 := by
  let f := fun i b => (kernel μ x y (x i)).p b / (kernel μ z y (z i)).p b
  have localF : ∀ i j, z i = z j → f i = f j := by
    intro i j h
    unfold f
    rw [h,sub i j h]
  change (∑ i, μ.p i * f i (y i)) ≤ 1
  rw [kernel_integrate_on μ z y f localF]
  apply le_trans _ μ.norm.le
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (μ.nonneg i)
  apply le_trans _ (kernel μ x y (x i)).norm.le
  apply Finset.sum_le_sum
  intro b _
  rcases ((kernel μ z y (z i)).nonneg b).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact (kernel μ x y (x i)).nonneg b
  · exact le_of_eq (mul_div_cancel₀ _ h.ne')

/-- If conditioning on z refines conditioning on x and leaves the
conditional entropy unchanged, the two likelihoods agree on the support. -/
theorem kernel_equal (sub : ∀ i j, z i = z j → x i = x j)
    (eq : entropy μ (fun w => (x w,y w)) - entropy μ x =
      entropy μ (fun w => (z w,y w)) - entropy μ z)
    {w : Ω} (hw : 0 < μ.p w) :
    (kernel μ x y (x w)).p (y w) = (kernel μ z y (z w)).p (y w) := by
  let q := fun i => (kernel μ x y (x i)).p (y i)
  let p := fun i => (kernel μ z y (z i)).p (y i)
  have score : (∑ i, μ.p i * (Real.log (q i) - Real.log (p i))) = 0 := by
    simp only [q,p,mul_sub,Finset.sum_sub_distrib,kernel_log]
    rw [show entropy μ x - entropy μ (fun i => (x i, y i)) =
          entropy μ z - entropy μ (fun i => (z i, y i)) by linarith only [eq], sub_self]
  have budget : (∑ i, μ.p i * (q i / p i - 1)) ≤ 0 := by
    simp only [q,p,mul_sub,mul_one,Finset.sum_sub_distrib,μ.norm]
    exact sub_nonpos.mpr (kernel_ratio μ x y z sub)
  by_contra ne
  have strict : (∑ i, μ.p i * (Real.log (q i) - Real.log (p i))) <
      ∑ i, μ.p i * (q i / p i - 1) := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (μ.nonneg i).eq_or_lt with hi | hi
      · simp only [← hi,zero_mul,le_refl]
      have hq : 0 < q i := kernel_pos μ x y hi
      have hp : 0 < p i := kernel_pos μ z y hi
      rw [← Real.log_div hq.ne' hp.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hi.le
    · refine ⟨w,Finset.mem_univ _,?_⟩
      have hq : 0 < q w := kernel_pos μ x y hw
      have hp : 0 < p w := kernel_pos μ z y hw
      rw [← Real.log_div hq.ne' hp.ne']
      apply mul_lt_mul_of_pos_left _ hw
      apply Real.log_lt_sub_one_of_pos (div_pos hq hp)
      exact fun h => ne ((div_eq_one_iff_eq hp.ne').mp h)
  rw [score] at strict
  exact (not_lt_of_ge budget) strict

/-- On any positive-mass conditioning fiber, the entire two conditional
laws agree, including coordinates absent from the finer fiber. -/
theorem kernel_equal_all (sub : ∀ i j, z i = z j → x i = x j)
    (eq : entropy μ (fun w => (x w,y w)) - entropy μ x =
      entropy μ (fun w => (z w,y w)) - entropy μ z)
    {w : Ω} (hw : 0 < μ.p w) (b : Y) :
    (kernel μ x y (x w)).p b = (kernel μ z y (z w)).p b := by
  have le (c : Y) : (kernel μ z y (z w)).p c ≤ (kernel μ x y (x w)).p c := by
    by_cases h : ∃ i, 0 < μ.p i ∧ z w = z i ∧ c = y i
    · obtain ⟨i,hi,hz,hy⟩ := h
      rw [hz,sub w i hz,hy]
      exact (kernel_equal μ x y z sub eq hi).symm.le
    · have zero : fiber μ (fun i => (z i,y i)) (z w,c) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split
        · rename_i pair
          rcases (μ.nonneg i).eq_or_lt with same | pos
          · exact same.symm
          · exact (h ⟨i,pos,congrArg Prod.fst pair,congrArg Prod.snd pair⟩).elim
        · rfl
      have empty : (kernel μ z y (z w)).p c = 0 := by
        unfold kernel
        rw [dif_pos (fiber_pos μ z hw)]
        exact (congrArg (· / fiber μ z (z w)) zero).trans (zero_div _)
      rw [empty]
      exact (kernel μ x y (x w)).nonneg c
  by_contra ne
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
    ⟨b,Finset.mem_univ _,lt_of_le_of_ne (le b) (Ne.symm ne)⟩
  rw [(kernel μ z y (z w)).norm,(kernel μ x y (x w)).norm] at strict
  exact lt_irrefl _ strict

/-- A test function can keep the full refined observation while drawing
its other argument using only the coarser observation. -/
theorem kernel_markov (sub : ∀ i j, z i = z j → x i = x j)
    (eq : entropy μ (fun w => (x w,y w)) - entropy μ x =
      entropy μ (fun w => (z w,y w)) - entropy μ z)
    (f : Z → Y → ℝ) :
    (∑ a, μ.p a * f (z a) (y a)) =
      ∑ a, μ.p a * ∑ b, (kernel μ x y (x a)).p b * f (z a) b := by
  rw [kernel_integrate μ z y f]
  apply Finset.sum_congr rfl
  intro a _
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha,zero_mul,zero_mul]
  · apply congrArg (μ.p a * ·)
    apply Finset.sum_congr rfl
    intro b _
    rw [kernel_equal_all μ x y z sub eq ha b]

#print axioms kernel_pos
#print axioms kernel_log
#print axioms kernel_integrate
#print axioms kernel_ratio
#print axioms kernel_equal
#print axioms kernel_equal_all
#print axioms kernel_markov

end PaperTools.Feedback
end
