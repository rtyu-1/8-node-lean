import Entropy.Shannon

/-!
# Finite shared-randomness feedback simulation

Each trial has an independent uniform color. An accepting trial overrides
the old encoder and reports its color and symbol. The receiver always uses
the first readable trial of the reported color. The bound below is on the
mass of *each* good symbol received in agreement by both endpoints; it is
not just an estimate on the overall error probability.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback

def score (a c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a + max 0 (1 - a - c) * score a c k

variable {X Y Z T S : Type} [Fintype T]

private theorem whole (B : ℕ) [NeZero B] (q : ℝ) :
    (∑ _ : Fin B, q / (B : ℝ)) = q := by
  have h : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm, div_mul_cancel₀ q h]

private theorem color_mass (ν : Law T) (B : ℕ) [NeZero B] (Q : T → Prop) :
    (∑ t, ∑ _ : Fin B, if Q t then ν.p t / (B : ℝ) else 0) =
      ∑ t, if Q t then ν.p t else 0 := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : Q t
  · simp only [if_pos h, whole]
  · simp [h]

private theorem color_read (ν : Law T) {B : ℕ} (m : Fin B) (R : T → Prop) :
    (∑ t, ∑ i : Fin B, if R t ∧ m = i then ν.p t / (B : ℝ) else 0) =
      (∑ t, if R t then ν.p t else 0) / (B : ℝ) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : R t <;> simp [h, div_eq_mul_inv]

private def alive {B : ℕ} (A R : T → Prop) (m : Fin B) (t : T) (i : Fin B) :=
  ¬ A t ∧ ¬ (R t ∧ m = i)

/-- With a fixed old message m, discard all new acceptances and all
readable trials of color m. Their union has mass at most a + b/B. -/
private theorem survival (ν : Law T) {B : ℕ} [NeZero B] (m : Fin B) (A R : T → Prop)
    {a b : ℝ} (ha : (∑ t, if A t then ν.p t else 0) = a)
    (hb : (∑ t, if R t then ν.p t else 0) ≤ b) :
    max 0 (1 - a - b / (B : ℝ)) ≤
      ∑ t, ∑ i : Fin B, if alive A R m t i then ν.p t / (B : ℝ) else 0 := by
  have hn (t : T) : 0 ≤ ν.p t / (B : ℝ) := div_nonneg (ν.nonneg t) (Nat.cast_nonneg _)
  apply max_le
  · refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => ?_
    split
    · exact hn t
    · exact le_rfl
  have d := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) B)
  rw [← color_read ν m R] at d
  rw [← color_mass ν B A] at ha
  have bound : 1 ≤
      (∑ t, ∑ i : Fin B, if alive A R m t i then ν.p t / (B : ℝ) else 0) +
      (∑ t, ∑ _ : Fin B, if A t then ν.p t / (B : ℝ) else 0) +
      (∑ t, ∑ i : Fin B, if R t ∧ m = i then ν.p t / (B : ℝ) else 0) := by
    rw [← ν.norm]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    conv_lhs => rw [← whole B (ν.p t)] -- replace only the target contribution
    apply Finset.sum_le_sum
    intro i _
    by_cases h : A t <;> by_cases k : R t ∧ m = i <;> simp [alive,h,k,hn t]
  linarith only [ha,d,bound]

private def send {B : ℕ} (cand : T → Y) (A : T → Prop) (u : Fin B × Y)
    (t : T) (i : Fin B) : Fin B × Y :=
  if A t then (i, cand t) else u

private def receive {B : ℕ} (cand : T → Y) (R : T → Prop) (d : Fin B → Y)
    (t : T) (i m : Fin B) : Y :=
  if R t ∧ m = i then cand t else d m

private abbrev both {B : ℕ} (u : Fin B × Y) (d : Fin B → Y) (y : Y) : Prop :=
  u.2 = y ∧ d u.1 = y

private theorem pointwise (ν : Law T) {B : ℕ} (cand : T → Y)
    (A R : T → Prop) (u : Fin B × Y) (d : Fin B → Y) (y : Y)
    (valid : ∀ t, A t → cand t = y → R t) (t : T) (i : Fin B) :
    (if A t ∧ cand t = y then ν.p t / (B : ℝ) else 0) +
    (if both u d y then
      (if alive A R u.1 t i then ν.p t / (B : ℝ) else 0) else 0) ≤
    (if both (send cand A u t i) (receive cand R d t i) y then ν.p t / (B : ℝ) else 0) := by
  have n := div_nonneg (ν.nonneg t) (Nat.cast_nonneg (α := ℝ) B)
  by_cases hit : A t
  · by_cases eq : cand t = y
    · simp [alive, hit, eq, send, receive, both, valid t hit eq]
    · simp [alive, hit, eq, send, both]
  by_cases collision : R t ∧ u.1 = i
  · have zero : ¬ alive A R u.1 t i := fun h => h.2 collision
    simp only [hit, false_and, if_false, zero, ite_self, add_zero]
    split
    · exact n
    · exact le_rfl
  · simp [hit, alive, send, both, receive, collision]

private theorem one_step (ν : Law T) {B : ℕ} [NeZero B]
    (cand : T → Y) (A R : T → Prop) (u : Fin B × Y) (d : Fin B → Y) (y : Y)
    (valid : ∀ t, A t → cand t = y → R t) {a b p : ℝ}
    (hits : (∑ t, if A t ∧ cand t = y then ν.p t else 0) = a * p)
    (ha : (∑ t, if A t then ν.p t else 0) = a)
    (hb : (∑ t, if R t then ν.p t else 0) ≤ b) :
    a * p + (if both u d y then max 0 (1 - a - b / (B : ℝ)) else 0) ≤
      ∑ t, ∑ i : Fin B,
        if both (send cand A u t i) (receive cand R d t i) y
        then ν.p t / (B : ℝ) else 0 := by
  have survive :
      (if both u d y then max 0 (1 - a - b / (B : ℝ)) else 0) ≤
      ∑ t, ∑ i : Fin B, if both u d y then
        (if alive A R u.1 t i then ν.p t / (B : ℝ) else 0) else 0 := by
    by_cases old : both u d y
    · simp only [if_pos old]
      exact survival ν u.1 A R ha hb
    · simp [old]
  apply le_trans (add_le_add le_rfl survive)
  have uniform : (∑ t, ∑ _ : Fin B, if A t ∧ cand t = y then ν.p t / (B : ℝ) else 0) =
      a * p := by
    rw [← hits]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : A t ∧ cand t = y
    · simp only [if_pos h, whole]
    · simp only [if_neg h, Finset.sum_const_zero]
  rw [← uniform]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
    pointwise ν cand A R u d y valid t i

private def nextLaw (ν : Law T) (B : ℕ) [NeZero B] [Fintype S] (w : Law S) :
    Law (S × T × Fin B) where
  p a := w.p a.1 * (ν.p a.2.1 / (B : ℝ))
  nonneg a := mul_nonneg (w.nonneg _) (div_nonneg (ν.nonneg _) (Nat.cast_nonneg _))
  norm := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, whole, ν.norm, mul_one, w.norm]

/-- A new trial is independent of the old random tape. Summing its
pointwise mass over old tapes gives a scalar lower-bound recurrence. -/
private theorem average_step [Fintype S] (ν : Law T) {B : ℕ} [NeZero B] (w : Law S)
    (cand : T → Y) (A R : T → Prop) (u : S → Fin B × Y) (d : S → Fin B → Y) (y : Y)
    (valid : ∀ t, A t → cand t = y → R t) {a b p : ℝ}
    (hits : (∑ t, if A t ∧ cand t = y then ν.p t else 0) = a * p)
    (ha : (∑ t, if A t then ν.p t else 0) = a)
    (hb : (∑ t, if R t then ν.p t else 0) ≤ b) :
    a * p + max 0 (1 - a - b / (B : ℝ)) *
        (∑ s, if both (u s) (d s) y then w.p s else 0) ≤
      ∑ q : S × T × Fin B, if both (send cand A (u q.1) q.2.1 q.2.2)
        (receive cand R (d q.1) q.2.1 q.2.2) y then (nextLaw ν B w).p q else 0 := by
  let c := max 0 (1 - a - b / (B : ℝ))
  have hw : a * p + c * (∑ s, if both (u s) (d s) y then w.p s else 0) =
      ∑ s, w.p s * (a * p + if both (u s) (d s) y then c else 0) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, w.norm, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    split
    · rw [mul_comm]
    · rw [mul_zero, mul_zero]
  apply hw.le.trans
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro s _
  have hi := mul_le_mul_of_nonneg_left
    (one_step ν cand A R (u s) (d s) y valid hits ha hb) (w.nonneg s)
  apply hi.trans
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [nextLaw]
  rw [mul_ite, mul_zero]

/-- A common finite seed and a B-ary forward message suffice. The lower
bound applies simultaneously to every admissible input and output triple,
without requiring any probability law on the input pairs. -/
theorem race [Nonempty Y] (ν : Law T) (candidate : T → Y) (accepts : X → T → Prop)
    (reads : Z → T → Prop) (B : ℕ) [NeZero B] (p : X → Y → ℝ) (good : X → Z → Y → Prop)
    {a b : ℝ} (_ha : 0 < a) (_hb : 0 ≤ b)
    (hits : ∀ x y, (∑ t, if accepts x t ∧ candidate t = y then ν.p t else 0) = a * p x y)
    (accept : ∀ x, (∑ t, if accepts x t then ν.p t else 0) = a)
    (readBound : ∀ z, (∑ t, if reads z t then ν.p t else 0) ≤ b)
    (compatible : ∀ x z t, good x z (candidate t) → accepts x t → reads z t) (k : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (w : Law S) (enc : X → S → Fin B × Y)
      (dec : Z → S → Fin B → Y), ∀ x z y, good x z y →
      p x y * score a (b / B) k ≤
        (∑ s, if (enc x s).2 = y ∧ dec z s (enc x s).1 = y then w.p s else 0) := by
  induction k with
  | zero =>
    let y₀ : Y := Classical.choice ‹Nonempty Y›
    let w : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    refine ⟨Unit, inferInstance, w, fun _ _ => (0,y₀), fun _ _ _ => y₀, ?_⟩
    intro x z y _
    rw [score, mul_zero]
    refine Finset.sum_nonneg fun s _ => ?_
    split
    · exact w.nonneg s
    · exact le_rfl
  | succ k ih =>
    obtain ⟨S, inst, w, enc, dec, old⟩ := ih
    refine ⟨S × T × Fin B, inferInstance, nextLaw ν B w,
      fun x q => send candidate (accepts x) (enc x q.1) q.2.1 q.2.2,
      fun z q => receive candidate (reads z) (dec z q.1) q.2.1 q.2.2, ?_⟩
    intro x z y goodY
    have valid (t : T) (ht : accepts x t) (hy : candidate t = y) : reads z t :=
      compatible x z t (hy.symm ▸ goodY) ht
    apply le_trans _ (average_step ν w candidate (accepts x) (reads z) (enc x) (dec z)
      y valid (hits x y) (accept x) (readBound z))
    rw [score, mul_add, mul_comm (p x y) a, mul_left_comm (p x y)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (old x z y goodY) (le_max_left _ _))

#print axioms race

end PaperTools.Feedback
end
