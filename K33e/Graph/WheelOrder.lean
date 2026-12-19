import K33e.Graph.SmallGraphs
import K33e.Graph.Reduction

/-! Labelled cycles of arbitrary finite length. The rim labels need only
be specified on the interval [0,k). -/
namespace K33e

universe u
variable {I : Type u} {H : Graph I} {h : I} {k : Nat} {r : Nat → I}

def RimEdge (k i j : Nat) :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)

structure WheelOrder {I : Type u} (H : Graph I) (h : I) (k : Nat) (r : Nat → I) : Prop where
  size : 4 ≤ k
  outside : ∀ ⦃i⦄, i < k → r i ≠ h
  injective : ∀ ⦃i j⦄, i < k → j < k → r i = r j → i = j
  cover : ∀ x, x = h ∨ ∃ i, i < k ∧ r i = x
  spoke : ∀ ⦃i⦄, i < k → H h (r i)
  rim : ∀ ⦃i j⦄, i < k → j < k → (H (r i) (r j) ↔ RimEdge k i j)

def IsWheel {I : Type u} (H : Graph I) := ∃ h k r, WheelOrder H h k r

def Classified {I : Type u} (H : Graph I) :=
  AtMost I 3 ∨ (∃ f, VertexIso K4 H f) ∨ (∃ f, VertexIso K5 H f) ∨
    (∃ f, VertexIso K5e H f) ∨ (∃ f, VertexIso Prism H f) ∨ IsWheel H

theorem walkInterval {P : I → Prop} (r : Nat → I) {a b : Nat} (le : a ≤ b)
    (inside : ∀ i, a ≤ i → i ≤ b → P (r i))
    (adj : ∀ i, a ≤ i → i < b → H (r i) (r (i+1))) : Walk H P (r a) (r b) := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    subst a
    exact .stay (inside 0 (by omega) (by omega))
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a; exact .stay (inside _ (by omega) (by omega))
    have ab : a ≤ b := by omega
    exact .join (ih ab (fun i l u => inside i l (by omega))
      (fun i l u => adj i l (by omega)))
      (.hop (inside _ ab (by omega)) (inside _ le (by omega)) (adj b ab (by omega)))

private def shift (k m i : Nat) := if i + m < k then i + m else i + m - k

theorem WheelOrder.rotate (w : WheelOrder H h k r) (m : Nat) (lt : m < k) :
    ∃ t, WheelOrder H h k t ∧ t 0 = r m := by
  let t := fun i => r (shift k m i)
  have bound : ∀ i, i < k → shift k m i < k := by
    intro i li; unfold shift; split <;> omega
  refine ⟨t, ?_, by simp [t, shift, lt]⟩
  constructor
  · exact w.size
  · exact fun i li => w.outside (bound i li)
  · intro i j li lj eq
    have ij := w.injective (bound i li) (bound j lj) eq
    unfold shift at ij
    split at ij <;> split at ij <;> omega
  · intro x
    rcases w.cover x with e | ⟨j, lj, eq⟩
    · exact .inl e
    right
    by_cases p : m ≤ j
    · refine ⟨j - m, by omega, ?_⟩
      have ident : shift k m (j - m) = j := by unfold shift; split <;> omega
      simp only [t, ident, eq]
    · refine ⟨k + j - m, by omega, ?_⟩
      have ident : shift k m (k + j - m) = j := by unfold shift; split <;> omega
      simp only [t, ident, eq]
  · exact fun i li => w.spoke (bound i li)
  · intro i j li lj
    apply (w.rim (bound i li) (bound j lj)).trans
    unfold RimEdge shift
    split <;> split <;> omega

theorem WheelOrder.near (w : WheelOrder H h k r) {x : I}
    (e : H (r 0) x) : x = h ∨ x = r 1 ∨ x = r (k-1) := by
  have size := w.size
  rcases w.cover x with eq | ⟨j, lj, rfl⟩
  · exact .inl eq
  have edge := (w.rim (by omega : 0 < k) lj).mp e
  unfold RimEdge at edge
  rcases (show j = 1 ∨ j = k-1 by omega) with e | e
  · exact .inr (.inl (congrArg r e))
  · exact .inr (.inr (congrArg r e))

theorem WheelOrder.iso4 (w : WheelOrder H h 4 r)
    (sym : Undirected H) (simple : Loopless H) :
    ∃ f, f 4 = h ∧ VertexIso Wheel4 H f := by
  let f : Fin 5 → I := fun i => if i.val = 4 then h else r i.val
  refine ⟨f, rfl, ?_⟩
  constructor
  · intro x y e
    unfold f at e
    split at e <;> split at e
    · omega
    · exact False.elim (w.outside (by omega : y.val < 4) e.symm)
    · exact False.elim (w.outside (by omega : x.val < 4) e)
    · exact Fin.ext (w.injective (by omega) (by omega) e)
  · intro x
    rcases w.cover x with eq | ⟨j, lj, eq⟩
    · exact ⟨4, eq.symm⟩
    · exact ⟨⟨j, by omega⟩, by simp [f, show j ≠ 4 by omega, eq]⟩
  · intro x y
    unfold f
    split <;> split
    · exact ⟨by unfold Wheel4; intro; omega, fun e => False.elim (simple h e)⟩
    · have g := w.spoke (by omega : y.val < 4)
      exact ⟨fun _ => g, by unfold Wheel4; intro; omega⟩
    · have g := sym (w.spoke (by omega : x.val < 4))
      exact ⟨fun _ => g, by unfold Wheel4; intro; omega⟩
    · rw [w.rim (by omega) (by omega)]
      unfold Wheel4 RimEdge
      omega

end K33e
