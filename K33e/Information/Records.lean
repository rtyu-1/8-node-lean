/- Extracted from rtyu-1/8-node-lean at 702febbdd09f2b211e54f209ded3d36ccd50b64f,
   lean/Records.lean (through the proof of by_entropy). Adapted imports,
   one documentation comment and namespace endings for the local project.

MIT License

Copyright (c) 2026 The 8-node-lean contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin

/-! The communication-sequence inequality for a finite probability law.

We work with equality of observations on two outcomes. In particular a signal
may have any alphabet, and the receiver's local state is computed from the
whole past, regardless of which transmissions are selected for charging.
-/

noncomputable section
namespace PaperTools
namespace Transcript

variable {Ω V : Type}

/-- The partition of the sample space induced by a finite observation.
An outcome can have zero probability. -/
structure Signal (Ω : Type) where
  rel : Ω → Ω → Prop
  equiv : Equivalence rel

def read {A : Type} (X : Ω → A) : Signal Ω :=
  ⟨fun x y => X x = X y, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

def join (X Y : Signal Ω) : Signal Ω :=
  ⟨fun a b => X.rel a b ∧ Y.rel a b,
    ⟨fun x => ⟨X.equiv.refl x, Y.equiv.refl x⟩,
      fun h => ⟨X.equiv.symm h.1, Y.equiv.symm h.2⟩,
      fun h h' => ⟨X.equiv.trans h.1 h'.1, Y.equiv.trans h.2 h'.2⟩⟩⟩

def bundle (X : V → Signal Ω) (s : Finset V) : Signal Ω :=
  ⟨fun a b => ∀ v ∈ s, (X v).rel a b,
    ⟨fun x v _ => (X v).equiv.refl x,
      fun h v hv => (X v).equiv.symm (h v hv),
      fun h g v hv => (X v).equiv.trans (h v hv) (g v hv)⟩⟩

def Refines (X Y : Signal Ω) := ∀ a b, X.rel a b → Y.rel a b

/-- A scheduled transmission. Different transmissions may use different
alphabets, including intermediate symbols that are themselves tuples. -/
structure Event (V Ω : Type) where
  sender : V
  receiver : V
  different : sender ≠ receiver
  alphabet : Type
  symbol : Ω → alphabet
  selected : Bool

def touches (e : Event V Ω) (v : V) : Prop := v = e.sender ∨ v = e.receiver

def payload (e : Event V Ω) := read e.symbol

variable [DecidableEq V]

/-- Retain the symbol at *both* endpoints and nowhere else. -/
def advance (B : V → Signal Ω) (e : Event V Ω) (v : V) : Signal Ω :=
  if v = e.sender ∨ v = e.receiver then join (payload e) (B v) else B v

variable (h : Signal Ω → ℝ)

/-- Conditional entropy h(X|Z). -/
def given (X Z : Signal Ω) : ℝ := h (join X Z) - h Z

/-- The receiver's pre-arrival state is read before appending the current
event. Both selected and unselected events are appended to the local states. -/
def incoming : List (Event V Ω) → (V → Signal Ω) → ℝ
  | [], _ => 0
  | e :: es, view =>
      (if e.selected then given h (payload e) (view e.receiver) else 0) +
        incoming es (advance view e)

/-- Basic inequalities needed by the telescoping proof. The instance for the network
model is provided in RecordsOnSet.lean. -/
structure EntropyRules : Prop where
  mono : ∀ X Y, Refines Y X → h X ≤ h Y
  drop : ∀ X B C, Refines C B → given h X C ≤ given h X B

variable {h}

theorem EntropyRules.eq (r : EntropyRules h) {X Y : Signal Ω}
    (f : ∀ a b, X.rel a b ↔ Y.rel a b) : h X = h Y :=
  le_antisymm (r.mono X Y (fun a b => (f a b).mpr)) (r.mono Y X (fun a b => (f a b).mp))

/-- A symbol that has zero conditional entropy can be recovered on all
positive-mass outcomes. We use this entropy version so no constraint is
needed on null outcomes. -/
def Known (h : Signal Ω → ℝ) (X : V → Signal Ω) (Z : Signal Ω)
    (e : Event V Ω) : Prop :=
  ∀ v, touches e v → given h (payload e) (join (X v) Z) = 0

/-- On recording a known symbol, exactly its conditional entropy is spent. -/
private theorem spent (r : EntropyRules h) (X Y B : Signal Ω)
    (known : given h Y (join X B) = 0) :
    given h X B = given h X (join Y B) + given h Y B := by
  have s : h (join X (join Y B)) = h (join X B) := by
    calc
      h (join X (join Y B)) = h (join Y (join X B)) :=
          r.eq (fun _ _ => ⟨fun p => ⟨p.2.1, p.1, p.2.2⟩, fun p => ⟨p.2.1, p.1, p.2.2⟩⟩)
      _ = _ := sub_eq_zero.mp known
  unfold given
  rw [s]
  linarith

/-- Recording a symbol changes the joint uncertainty by at most its charge
in the public tape. -/
private theorem public_step (r : EntropyRules h) (X Y P : Signal Ω) :
    given h X P ≤ given h X (join Y P) + given h Y P := by
  have s := r.mono (join X P) (join X (join Y P)) (fun _ _ p => ⟨p.1, p.2.2⟩)
  unfold given
  linarith

private theorem residual (r : EntropyRules h) (X : V → Signal Ω) (P : Signal Ω)
    (T : V → Signal Ω) (cover : ∀ v, Refines P (T v)) (s : Finset V) :
    given h (bundle X s) P ≤ ∑ v ∈ s, given h (X v) (T v) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : h (join (bundle X ∅) P) = h P :=
      r.eq (fun _ _ => ⟨And.right, fun hp => ⟨fun v hv => (Finset.notMem_empty v hv).elim, hp⟩⟩)
    simp [given, e]
  | @insert v s hv ih =>
    have e : h (join (bundle X (insert v s)) P) =
        h (join (X v) (join (bundle X s) P)) := by
      apply r.eq
      intro a b
      constructor
      · intro p
        exact ⟨p.1 v (Finset.mem_insert_self _ _),
          fun w hw => p.1 w (Finset.mem_insert_of_mem hw), p.2⟩
      · intro p
        refine ⟨?_, p.2.2⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact p.1
        · exact p.2.1 w hw
    have d := r.drop (X v) (T v) (join (bundle X s) P) (fun a b p => cover v a b p.2)
    rw [Finset.sum_insert hv]
    unfold given at *
    rw [e]
    linarith

variable [Fintype V]

private theorem sum_step (r : EntropyRules h) (X T : V → Signal Ω) (Z : Signal Ω)
    (e : Event V Ω) (recover : Known h X Z e) (hz : ∀ v, Refines (T v) Z) :
    (∑ v, given h (X v) (T v)) =
    (∑ v, given h (X v) (advance T e v)) +
      (given h (payload e) (T e.sender) + given h (payload e) (T e.receiver)) := by
  have eq (v : V) : given h (X v) (T v) = given h (X v) (advance T e v) +
      ((if v = e.sender then given h (payload e) (T e.sender) else 0) +
       (if v = e.receiver then given h (payload e) (T e.receiver) else 0)) := by
    have aux (hv : touches e v) : given h (payload e) (join (X v) (T v)) = 0 := by
      apply le_antisymm
      · rw [← recover v hv]
        exact r.drop _ _ _ (fun a b p => ⟨p.1, hz v a b p.2⟩)
      · exact sub_nonneg.mpr (r.mono _ _ (fun _ _ p => p.2))
    by_cases hs : v = e.sender
    · have sp := spent r (X v) (payload e) (T v) (aux (.inl hs))
      subst v
      simpa [advance, e.different] using sp
    by_cases hr : v = e.receiver
    · have sp := spent r (X v) (payload e) (T v) (aux (.inr hr))
      subst v
      simpa [advance, Ne.symm e.different] using sp
    simp [advance, hs, hr]
  rw [Finset.sum_congr rfl (fun v _ => eq v)]
  simp [Finset.sum_add_distrib]

omit [Fintype V] in
private theorem advance_refines (A : V → Signal Ω) (e : Event V Ω) (v : V) :
    Refines (advance A e v) (A v) := by
  unfold advance
  split
  · exact fun _ _ hz => hz.2
  · exact fun _ _ hz => hz

omit [Fintype V] in
private theorem advance_cover {P : Signal Ω} {T : V → Signal Ω}
    (cover : ∀ v, Refines P (T v)) (e : Event V Ω) :
    ∀ v, Refines (join (payload e) P) (advance T e v) := by
  intro v a b hab
  unfold advance
  split
  · exact ⟨hab.1, cover v a b hab.2⟩
  · exact cover v a b hab.2

omit [Fintype V] in
private theorem advance_both {A T : V → Signal Ω}
    (cov : ∀ v, Refines (A v) (T v)) (e : Event V Ω) :
    ∀ v, Refines (advance A e v) (advance T e v) := by
  intro v a b
  unfold advance
  split
  · exact fun hab => ⟨hab.1, cov v a b hab.2⟩
  · exact cov v a b

/-- P contains the selected public transcript, T each selected local tape
and A the entire local view, all conditioned on Z. Only the local view
grows at an unselected event. -/
private theorem propagate (r : EntropyRules h) (X : V → Signal Ω) (Z : Signal Ω)
    (es : List (Event V Ω)) (recover : ∀ e ∈ es, e.selected = true → Known h X Z e)
    (P : Signal Ω) (T A : V → Signal Ω)
    (cover : ∀ v, Refines P (T v)) (localCover : ∀ v, Refines (A v) (T v))
    (hz : ∀ v, Refines (T v) Z) :
    given h (bundle X Finset.univ) P + incoming h es A ≤
      ∑ v, given h (X v) (T v) := by
  induction es generalizing P T A with
  | nil => simpa [incoming] using residual r X P T cover Finset.univ
  | cons e es ih =>
    have tail : ∀ f ∈ es, f.selected = true → Known h X Z f :=
      fun f hf => recover f (List.mem_cons_of_mem e hf)
    rw [incoming]
    by_cases choose : e.selected = true
    · rw [if_pos choose, sum_step r X T Z e (recover e List.mem_cons_self choose) hz]
      have ih' := ih tail _ _ _ (advance_cover cover e) (advance_both localCover e)
        (fun v a b p => hz v a b (advance_refines T e v a b p))
      have send := r.drop (payload e) _ _ (cover e.sender)
      have recv := r.drop (payload e) _ _ (localCover e.receiver)
      have pub := public_step r (bundle X Finset.univ) (payload e) P
      linarith
    · rw [if_neg choose, zero_add]
      exact ih tail P T (advance A e) cover
        (fun v a b p => localCover v a b (advance_refines A e v a b p)) hz

theorem by_entropy (r : EntropyRules h) (X I : V → Signal Ω) (Z : Signal Ω)
    (es : List (Event V Ω)) (recover : ∀ e ∈ es, e.selected = true → Known h X Z e) :
    incoming h es (fun v => join (I v) Z) ≤
      (∑ v, given h (X v) Z) - given h (bundle X Finset.univ) Z := by
  have p := propagate r X Z es recover Z (fun _ => Z) (fun v => join (I v) Z)
    (fun _ _ _ a => a) (fun _ _ _ p => p.2) (fun _ _ _ a => a)
  linarith

end Transcript
end PaperTools
end
