import K33e.Protocol.Replay

/-! Products of finite probability spaces for two independent protocols. -/
noncomputable section
namespace K33e.Capacity
open Probability Protocol
open scoped Classical

variable {A B Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

def product (D : Law Ω) (E : Law Ψ) : Law (Ω × Ψ) where
  p z := D.p z.1 * E.p z.2
  pos z := mul_pos (D.pos _) (E.pos _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, E.total, D.total]

def both (X : A → Setoid Ω) (Y : B → Setoid Ψ) : A ⊕ B → Setoid (Ω × Ψ) :=
  Sum.elim (fun a => (X a).comap Prod.fst) (fun b => (Y b).comap Prod.snd)

variable (D : Law Ω) (E : Law Ψ)

theorem first_expect (f : Ω → ℝ) :
    (product D E).expect (fun z => f z.1) = D.expect f := by
  unfold Law.expect
  rw [Fintype.sum_prod_type]
  simp [product, ← Finset.sum_mul, ← Finset.mul_sum, E.total]

theorem second_expect (g : Ψ → ℝ) :
    (product D E).expect (fun z => g z.2) = E.expect g := by
  unfold Law.expect
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [product, ← Finset.sum_mul, D.total]

private theorem view_mass (X : A → Setoid Ω) (Y : B → Setoid Ψ)
    (P : A ⊕ B → Prop) (a : Ω × Ψ) :
    (product D E).mass (view (both X Y) P) a =
    D.mass (view X (fun i => P (.inl i))) a.1 *
    E.mass (view Y (fun j => P (.inr j))) a.2 := by
  let L := view X (fun i => P (.inl i))
  let R := view Y (fun j => P (.inr j))
  have iff (z : Ω × Ψ) :
      (view (both X Y) P).r a z ↔ L.r a.1 z.1 ∧ R.r a.2 z.2 := by
    constructor
    · exact fun h => ⟨fun i hi => h (.inl i) hi, fun j hj => h (.inr j) hj⟩
    · rintro ⟨u,v⟩ (i|j) h
      · exact u i h
      · exact v j h
  unfold Law.mass Law.expect
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [iff]
  by_cases l : L.r a.1 i <;> by_cases r : R.r a.2 j <;> simp [product, L, R] at l r ⊢ <;>
    simp [l,r]

theorem independent {X : A → Setoid Ω} {Y : B → Setoid Ψ}
    (P : A ⊕ B → Prop)
    (left : ProductInputs D X (fun i => P (.inl i)))
    (right : ProductInputs E Y (fun j => P (.inr j))) :
    ProductInputs (product D E) (both X Y) P := by
  rintro (i | j) h a
  · have mass : (product D E).mass (both X Y (.inl i)) a = D.mass (X i) a.1 :=
      first_expect D E (fun b => if (X i).r a.1 b then 1 else 0)
    rw [mass, view_mass, view_mass]
    simp only [Protocol.insert, Ne, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, and_true, false_or]
    have t := left i h a.1
    unfold Protocol.insert at t
    simp only [Ne] at t
    rw [t, mul_assoc]
  · have mass : (product D E).mass (both X Y (.inr j)) a = E.mass (Y j) a.2 :=
      second_expect D E (fun b => if (Y j).r a.2 b then 1 else 0)
    rw [mass, view_mass, view_mass]
    simp only [Protocol.insert, Ne, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, and_true, false_or]
    have t := right j h a.2
    unfold Protocol.insert at t
    simp only [Ne] at t
    rw [t, mul_left_comm]

end K33e.Capacity
