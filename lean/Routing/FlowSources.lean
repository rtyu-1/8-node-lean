import Routing.FlowUniform
import Routing.FlowTransfer

/-! Product inputs represented by observable masks. -/
noncomputable section
open scoped Classical
namespace PaperTools.Flow
open NCC41.ZeroRecovery NCC41.Paper.Constructive

def slot : ℕ → Mask
  | 0 => [true]
  | i+1 => false :: slot i

theorem agree_slot {Ω : Type} (v : ℕ → Ω → ℕ) (i : ℕ) (x y : Ω) :
    agree v (slot i) x y ↔ v i x = v i y := by
  induction i generalizing v with
  | zero => simp [slot,agree]
  | succ i ih => simpa [slot,agree] using ih (fun j => v (j+1))

/-- Every designated source observation is a lossless representation
of precisely its own letter. -/
def Represents (g : Diagram) (D : ℕ → Type)
    (v : ℕ → ((i : g.ids.toFinset) → D i) → ℕ) : Prop :=
  ∀ i : g.ids.toFinset, ∀ x y, agree v (g.value i) x y ↔ x i = y i

variable {g : Diagram} (D : ℕ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    {v : ℕ → ((i : g.ids.toFinset) → D i) → ℕ}

private theorem input_mass (rep : Represents g D v) (i : g.ids.toFinset)
    (x : (j : g.ids.toFinset) → D j) :
    mass (uniform _) (agree v (g.value i)) x = (Fintype.card (D i) : ℝ)⁻¹ := by
  have eq : agree v (g.value i) = (fun a b => a i = b i) := by
    funext a b
    exact propext (rep i a b)
  rw [eq]
  exact coordinate_mass i x

theorem source_entropy (rep : Represents g D v) (i : ℕ) (hi : i ∈ g.ids) :
    ent (uniform _) v (g.value i) = Real.log (Fintype.card (D i)) / Real.log 2 :=
  H_uniform_mass _ (input_mass D rep ⟨i,List.mem_toFinset.mpr hi⟩)

theorem sources_uniform (rep : Represents g D v) : UniformMessages g (uniform _) v := by
  intro i hi
  exact ⟨Fintype.card (D i),Fintype.card_pos,
    input_mass D rep ⟨i,List.mem_toFinset.mpr hi⟩⟩

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
private theorem ignore (rep : Represents g D v) (i : g.ids.toFinset)
    (J : List ℕ) (sub : J ⊆ g.ids) (fresh : i.val ∉ J)
    (K : NCC41.Paper.Bound.Bits) (x y z : (j : g.ids.toFinset) → D j)
    (sameOther : ∀ j, j ≠ i → y j = z j) :
    agree v (Data.collect g.value K J) x y ↔ agree v (Data.collect g.value K J) x z := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    let k : g.ids.toFinset := ⟨j,List.mem_toFinset.mpr (sub List.mem_cons_self)⟩
    obtain ⟨ne,out⟩ : i.val ≠ j ∧ i.val ∉ J := by simpa using fresh
    have h : k ≠ i := fun eq => ne (congrArg Subtype.val eq.symm)
    have tag : agree v (g.value j) x y ↔ agree v (g.value j) x z := by
      change agree v (g.value k) x y ↔ agree v (g.value k) x z
      rw [rep k,rep k,sameOther k h]
    rw [Data.collect,agree_join,agree_join,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) out]
    cases K j <;> simp [tag,agree_empty]

theorem sources_independent (rep : Represents g D v) : IndependentInputs g (uniform _) v := by
  intro i hi J sub fresh K x
  let k : g.ids.toFinset := ⟨i,List.mem_toFinset.mpr hi⟩
  let Z := Data.collect g.value K J
  have eq : agree v (join (g.value i) Z) =
      (fun a b => a k = b k ∧ agree v Z a b) := by
    funext a b
    exact propext ((agree_join v _ _ a b).trans (and_congr_left' (rep k a b)))
  change mass (uniform _) (agree v (join (g.value i) Z)) x =
    mass (uniform _) (agree v (g.value k)) x * mass (uniform _) (agree v Z) x
  rw [eq,input_mass D rep k]
  have factor := product_mass k (x k) (agree v Z x) (ignore D rep k J sub fresh K x)
  apply Eq.trans _ factor
  unfold mass
  apply Finset.sum_congr rfl
  intro y _
  by_cases both : x k = y k ∧ agree v Z x y
  · rw [if_pos both,if_pos both]
  · rw [if_neg both,if_neg both]

end PaperTools.Flow
