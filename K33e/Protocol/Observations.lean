import K33e.Protocol.Views
import K33e.Information.Law

/-!
# Protocol assumptions on a finite probability space

The equivalence classes of a label are its possible observations. An encoder
is a function on the quotient by equality of the local view. Independent
inputs are expressed by factorization of joint cell masses. Neither of these
conditions refers to entropy.
-/

noncomputable section

namespace K33e.Protocol

open K33e.Probability
open scoped Classical

variable {A Ω V : Type} [Fintype Ω] {D : Law Ω} {X : A → Setoid Ω}
  {raw : A → Prop} {x : A} {S : A → Prop}

/-- Independence of each input from the tuple of all other inputs. -/
def ProductInputs (D : Law Ω) (X : A → Setoid Ω) (raw : A → Prop) : Prop :=
  ∀ x, raw x → ∀ a,
    D.mass (view X (insert x (fun i => raw i ∧ i ≠ x))) a =
      D.mass (X x) a * D.mass (view X (fun i => raw i ∧ i ≠ x)) a

theorem inc_of_factor (D : Law Ω) (X : A → Setoid Ω) (x : A) (S : A → Prop)
    (hf : ∀ a, D.mass (view X (insert x S)) a = D.mass (X x) a * D.mass (view X S) a) :
    inc (D.H X) x S = D.entropy (X x) := by
  unfold inc Law.H Law.entropy
  rw [← sub_div, ← D.expect_sub]
  apply congrArg (· / Real.log 2)
  apply D.expect_congr
  intro a
  rw [hf, Real.log_mul (D.mass_pos _ _).ne' (D.mass_pos _ _).ne']
  ring

theorem inc_blank (D : Law Ω) (X : A → Setoid Ω) (x : A) :
    inc (D.H X) x (blank A) = D.entropy (X x) := by
  apply inc_of_factor
  intro a
  have trivialView : ∀ a b, (view X (blank A)).r a b := fun _ _ _ h => False.elim h
  have eq : view X (insert x (blank A)) = X x := by
    rw [view_insert]
    exact Setoid.ext (fun a b => ⟨fun h => h.1, fun h => ⟨h, trivialView a b⟩⟩)
  have one : D.mass (view X (blank A)) a = 1 := by
    unfold Law.mass
    simp only [trivialView, if_true, Law.expect_const]
  rw [eq, one, mul_one]

theorem ProductInputs.independent (prod : ProductInputs D X raw) :
    Independent (D.H X) raw := by
  intro x hx
  rw [inc_blank]
  exact inc_of_factor _ _ _ _ (prod x hx)

/-- Functional dependence on the view forces zero conditional entropy. -/
theorem inc_of_functional (D : Law Ω) (X : A → Setoid Ω) (x : A) (S : A → Prop)
    (hf : ∀ a b, (view X S).r a b → (X x).r a b) :
    inc (D.H X) x S = 0 := by
  have eq : view X (insert x S) = view X S := by
    rw [view_insert]
    exact Setoid.ext (fun a b => ⟨fun h => h.2, fun h => ⟨hf a b h, h⟩⟩)
  unfold inc Law.H
  rw [eq, sub_self]

variable {edge : V → V → Prop} {W : Views V A} {e : Send V A ℝ}

/-- The channel symbol is a deterministic finite-alphabet function of the
sender's current observations, with the full alphabet charged on its edge. -/
def Encoded (X : A → Setoid Ω) (edge : V → V → Prop) (W : Views V A)
    (e : Send V A ℝ) : Prop :=
  edge e.sender e.receiver ∧
  ∃ n : ℕ, 0 < n ∧ e.cost = Real.log n / Real.log 2 ∧
    ∃ encode : Quotient (view X (W e.sender)) → Fin n,
      X e.label = Setoid.ker (fun a => encode (Quotient.mk _ a))

def Scheduled (X : A → Setoid Ω) (edge : V → V → Prop) (W : Views V A) :
    List (Send V A ℝ) → Prop
  | [] => True
  | e :: es => Encoded X edge W e ∧ Scheduled X edge (receive W e) es

theorem Encoded.causal (enc : Encoded X edge W e) (D : Law Ω) :
    inc (D.H X) e.label (W e.sender) = 0 := by
  obtain ⟨_, _, _, _, encode, he⟩ := enc
  apply inc_of_functional
  intro a b hab
  rw [he]
  exact congrArg encode (Quotient.sound hab)

/-! ## A concrete source of independent inputs -/

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  p _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul, hc]

variable [Nonempty Ω]

/-- A coordinate in a uniformly chosen pair is uniform. -/
theorem mass_projection {I J : Type} [Fintype I] [Fintype J] (E : Ω ≃ I × J)
    (Z : Setoid Ω) (hz : ∀ a b, Z.r a b ↔ (E a).1 = (E b).1) (a : Ω) :
    (uniform Ω).mass Z a = (Fintype.card I : ℝ)⁻¹ := by
  have : Nonempty J := Nonempty.map (fun a => (E a).2) inferInstance
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  unfold Law.mass Law.expect
  rw [Fintype.sum_equiv E _ (fun b => if (E a).1 = b.1 then (Fintype.card Ω : ℝ)⁻¹ else 0)
    (fun b => by simp only [uniform, hz, mul_ite, mul_zero, mul_one])]
  rw [Fintype.sum_prod_type, Fintype.card_congr E, Fintype.card_prod]
  simp only [Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ hj, one_mul]

theorem mass_singleton (Z : Setoid Ω) (hz : ∀ a b, Z.r a b ↔ a = b) (a : Ω) :
    (uniform Ω).mass Z a = (Fintype.card Ω : ℝ)⁻¹ :=
  mass_projection (Equiv.prodUnique Ω Unit).symm Z hz a

/-- Observation of complementary coordinates of a uniform pair factors. -/
theorem pair_factor {I J : Type} [Fintype I] [Fintype J] (E : Ω ≃ I × J)
    (U Z : Setoid Ω) (hu : ∀ a b, U.r a b ↔ (E a).1 = (E b).1)
    (hz : ∀ a b, Z.r a b ↔ (E a).2 = (E b).2) (a : Ω) :
    (uniform Ω).mass (pair U Z) a = (uniform Ω).mass U a * (uniform Ω).mass Z a := by
  have eq : ∀ a b, (pair U Z).r a b ↔ a = b := by
    intro a b
    change U.r a b ∧ Z.r a b ↔ a = b
    rw [hu, hz, ← Prod.ext_iff, E.injective.eq_iff]
  rw [mass_singleton _ eq, mass_projection E U hu,
    mass_projection (E.trans (Equiv.prodComm I J)) Z hz,
    Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul, mul_inv]

/-- The complete message tuple is sampled uniformly. Its labels have the
given coordinate alphabets. The same condition permits distinct alphabet
sizes and any finite number of private seeds. -/
structure Coordinates (X : A → Setoid Ω) (raw : A → Prop)
    (B : {x // raw x} → Type) where
  pack : Ω ≃ ((i : {x // raw x}) → B i)
  reads : ∀ x (hx : raw x) a b,
    (X x).r a b ↔ pack a ⟨x, hx⟩ = pack b ⟨x, hx⟩

variable {B : {x // raw x} → Type} [Fintype {x // raw x}] [∀ i, Fintype (B i)]

theorem Coordinates.productInputs (c : Coordinates X raw B) :
    ProductInputs (uniform Ω) X raw := by
  intro x hx a
  let i : {x // raw x} := ⟨x, hx⟩
  let E := c.pack.trans (Equiv.piSplitAt i B)
  rw [view_insert]
  refine pair_factor E _ _ (c.reads x hx) ?_ a
  intro b d
  change (∀ y, raw y ∧ y ≠ x → (X y).r b d) ↔
    (fun j : {j // j ≠ i} => c.pack b j.val) = (fun j : {j // j ≠ i} => c.pack d j.val)
  constructor
  · intro h
    funext j
    exact (c.reads _ j.val.property _ _).mp
      (h j.val.val ⟨j.val.property, fun he => j.property (Subtype.ext he)⟩)
  · intro h y hy
    have hne : (⟨y, hy.1⟩ : {x // raw x}) ≠ i :=
      fun he => hy.2 (congrArg Subtype.val he)
    exact (c.reads _ hy.1 _ _).mpr (congrFun h ⟨_, hne⟩)

theorem Coordinates.uniformMass (c : Coordinates X raw B) (x : A) (hx : raw x) (a : Ω) :
    (uniform Ω).mass (X x) a = (Fintype.card (B ⟨x, hx⟩) : ℝ)⁻¹ :=
  mass_projection (c.pack.trans (Equiv.piSplitAt ⟨x, hx⟩ B)) _ (c.reads x hx) a

end K33e.Protocol
