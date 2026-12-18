import Entropy.Shannon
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

/-- Basic inequalities needed by the telescoping proof. They are proved for
finite probability laws at the end of this file. -/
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

variable [Fintype Ω]

def bits (μ : Law Ω) (A : Signal Ω) : ℝ := H μ A.rel

theorem bits_rules (μ : Law Ω) : EntropyRules (bits μ) := by
  refine ⟨fun _ Y f => H_mono μ Y.equiv f, ?_⟩
  intro X B C f
  have hs := H_strong μ (join X B).equiv C.equiv B.equiv (fun _ _ p => p.2) f
  have eq : H μ (fun a b => (join X B).rel a b ∧ C.rel a b) = H μ (join X C).rel :=
    H_congr μ (fun a b =>
      ⟨fun p => ⟨p.1.1, p.2⟩, fun p => ⟨⟨p.1, f a b p.2⟩, p.2⟩⟩)
  rw [eq] at hs
  exact hs

open scoped Classical in
theorem known_of_recovery (μ : Law Ω) (Y B : Signal Ω)
    (recover : ∀ a b, 0 < μ.p a → 0 < μ.p b → B.rel a b → Y.rel a b) :
    given (bits μ) Y B = 0 := by
  apply sub_eq_zero.mpr
  unfold bits H
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  have hm : mass μ (join Y B).rel a = mass μ B.rel a := by
    apply Finset.sum_congr rfl
    intro b _
    rcases (μ.nonneg b).eq_or_lt with hb | hb
    · simp only [← hb, ite_self]
    have e : (join Y B).rel a b ↔ B.rel a b :=
      ⟨And.right, fun p => ⟨recover a b ha hb p, p⟩⟩
    simp only [e]
  rw [hm]

theorem given_read (μ : Law Ω) {A C : Type} (X : Ω → A) (Z : Ω → C) :
    given (bits μ) (read X) (read Z) =
      entropy μ (fun ω => (X ω, Z ω)) - entropy μ Z := by
  apply congrArg (fun h => h - entropy μ Z)
  apply H_congr
  intro a b
  exact Prod.mk.injEq _ _ _ _ |>.symm |> Iff.of_eq

omit [DecidableEq V] in
theorem given_bundle (μ : Law Ω) {A : V → Type} {C : Type} (X : ∀ v, Ω → A v) (Z : Ω → C) :
    given (bits μ) (bundle (fun v => read (X v)) Finset.univ) (read Z) =
      entropy μ (fun ω => ((fun v => X v ω), Z ω)) - entropy μ Z := by
  apply congrArg (fun h => h - entropy μ Z)
  apply H_congr
  intro a b
  exact ⟨fun p => Prod.ext (funext (fun v => p.1 v (Finset.mem_univ v))) p.2,
    fun p => ⟨fun v _ => congrFun (congrArg Prod.fst p) v, congrArg Prod.snd p⟩⟩

end Transcript

open Transcript

/-- Communication-sequence inequality in bits. Each event can be selected
independently. The initial local view contains the vertex's input and the
common conditioning variable. At every event, including those left out of
the sum, the symbol is appended to both endpoint views. Recovery is required
only for selected events and only on the support of the law. -/
theorem records {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
    (μ : Law Ω) {A B : V → Type} {C : Type}
    (X : ∀ v, Ω → A v) (I : ∀ v, Ω → B v) (Z : Ω → C)
    (es : List (Event V Ω))
    (recover : ∀ e ∈ es, e.selected = true → ∀ v, touches e v →
      ∀ a b, 0 < μ.p a → 0 < μ.p b → X v a = X v b → Z a = Z b → e.symbol a = e.symbol b) :
    incoming (bits μ) es (fun v => join (read (I v)) (read Z)) ≤
      (∑ v, (entropy μ (fun ω => (X v ω, Z ω)) - entropy μ Z)) -
      (entropy μ (fun ω => ((fun v => X v ω), Z ω)) - entropy μ Z) := by
  have known : ∀ e ∈ es, e.selected = true →
      Known (bits μ) (fun v => read (X v)) (read Z) e := by
    intro e he sel v hv
    exact known_of_recovery μ _ _
      (fun a b pa pb p => recover e he sel v hv a b pa pb p.1 p.2)
  have bound := by_entropy (bits_rules μ) (fun v => read (X v)) (fun v => read (I v))
    (read Z) es known
  rw [given_bundle μ X Z] at bound
  simpa only [given_read] using bound

namespace Transcript
variable {Ω V : Type} [DecidableEq V] {B : V → Type} {C : Type}
    (I : ∀ v, Ω → B v) (Z : Ω → C)

/-- The actual information of vertex v on the prefix ps, together with Z.
A missing symbol is coded by none at nonincident positions. -/
def localHistory (ps : List (Event V Ω)) (v : V) (ω : Ω) :
    B v × C × ((j : Fin ps.length) → Option (ps.get j).alphabet) :=
  (I v ω, Z ω, fun j =>
    if v = (ps.get j).sender ∨ v = (ps.get j).receiver then some ((ps.get j).symbol ω)
    else none)

theorem localHistory_eq (ps : List (Event V Ω)) (v : V) (a b : Ω) :
    localHistory I Z ps v a = localHistory I Z ps v b ↔
    I v a = I v b ∧ Z a = Z b ∧
      ∀ e ∈ ps, touches e v → e.symbol a = e.symbol b := by
  simp only [localHistory, Prod.mk.injEq]
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · intro e he hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    have eq := congrFun h.2.2 j
    simpa only [if_pos (show v = (ps.get j).sender ∨ v = (ps.get j).receiver from hv),
      Option.some.injEq] using eq
  · funext j
    split
    · exact congrArg some (h.2.2 (ps.get j) (List.get_mem ps j) ‹_›)
    · rfl

private theorem signal_ext {S T : Signal Ω}
    (h : ∀ a b, S.rel a b ↔ T.rel a b) : S = T := by
  have h' : S.rel = T.rel := funext fun a => funext fun b => propext (h a b)
  cases S
  cases T
  simp only at h'
  cases h'
  rfl

theorem advance_localHistory (ps : List (Event V Ω)) (e : Event V Ω) :
    advance (fun v => read (localHistory I Z ps v)) e =
      (fun v => read (localHistory I Z (ps ++ [e]) v)) := by
  funext v
  apply signal_ext
  intro a b
  unfold advance
  split
  · rename_i hv
    change (e.symbol a = e.symbol b ∧ localHistory I Z ps v a = localHistory I Z ps v b) ↔
      localHistory I Z (ps ++ [e]) v a = localHistory I Z (ps ++ [e]) v b
    rw [localHistory_eq, localHistory_eq]
    constructor
    · rintro ⟨he,hi,hz,hs⟩
      refine ⟨hi,hz,?_⟩
      intro f hf touch
      rcases List.mem_append.mp hf with hf|hf
      · exact hs f hf touch
      · have : f = e := List.mem_singleton.mp hf
        subst f
        exact he
    · rintro ⟨hi,hz,hs⟩
      exact ⟨hs e (by simp) hv, hi, hz, fun f hf => hs f (List.mem_append_left _ hf)⟩
  · rename_i hv
    change localHistory I Z ps v a = localHistory I Z ps v b ↔
      localHistory I Z (ps ++ [e]) v a = localHistory I Z (ps ++ [e]) v b
    rw [localHistory_eq, localHistory_eq]
    constructor
    · rintro ⟨hi,hz,hs⟩
      refine ⟨hi,hz,?_⟩
      intro f hf touch
      rcases List.mem_append.mp hf with hf|hf
      · exact hs f hf touch
      · have : f = e := List.mem_singleton.mp hf
        subst f
        exact (hv touch).elim
    · rintro ⟨hi,hz,hs⟩
      exact ⟨hi,hz,fun f hf => hs f (List.mem_append_left _ hf)⟩

variable [Fintype Ω]

def slot (μ : Law Ω) (ps : List (Event V Ω)) (e : Event V Ω) : ℝ :=
  let U := localHistory I Z ps e.receiver
  if e.selected then entropy μ (fun a => (e.symbol a, U a)) - entropy μ U else 0

theorem incoming_eq (μ : Law Ω) (es ps : List (Event V Ω)) :
    incoming (bits μ) es (fun v => read (localHistory I Z ps v)) =
    ∑ j : Fin es.length, slot I Z μ (ps ++ es.take j.val) (es.get j) := by
  induction es generalizing ps with
  | nil => simp [incoming]
  | cons e es ih =>
    rw [incoming, advance_localHistory, ih]
    erw [Fin.sum_univ_succ (n := es.length)]
    apply congrArg₂ (· + ·)
    · simp only [payload, given_read, Fin.val_zero, List.take_zero, List.append_nil,
        List.get_cons_zero]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [List.append_assoc]
      rfl

omit [Fintype Ω] in
theorem start_history :
    (fun v => join (read (I v)) (read Z)) =
    (fun v => read (localHistory I Z [] v)) := by
  funext v
  apply signal_ext
  intro a b
  change (I v a = I v b ∧ Z a = Z b) ↔ localHistory I Z [] v a = localHistory I Z [] v b
  rw [localHistory_eq]
  simp

end Transcript

/-- The same inequality directly as a sum of conditional Shannon entropies.
The sum is indexed by actual time slots, so repeated payloads and repeated
endpoints are allowed. No entropy laws or protocol interpretation are inputs. -/
theorem communication_sequence {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
    (μ : Law Ω) {A B : V → Type} {C : Type}
    (X : ∀ v, Ω → A v) (I : ∀ v, Ω → B v) (Z : Ω → C)
    (es : List (Event V Ω))
    (recover : ∀ e ∈ es, e.selected = true → ∀ v, touches e v →
      ∀ a b, 0 < μ.p a → 0 < μ.p b → X v a = X v b → Z a = Z b → e.symbol a = e.symbol b) :
    (∑ j : Fin es.length,
      let e := es.get j
      let U := localHistory I Z (es.take j.val) e.receiver
      if e.selected then entropy μ (fun a => (e.symbol a, U a)) - entropy μ U else 0) ≤
      (∑ v, (entropy μ (fun ω => (X v ω, Z ω)) - entropy μ Z)) -
      (entropy μ (fun ω => ((fun v => X v ω), Z ω)) - entropy μ Z) := by
  have h := records μ X I Z es recover
  rw [start_history, incoming_eq] at h
  simp only [List.nil_append] at h
  exact h

#print axioms PaperTools.records
#print axioms PaperTools.communication_sequence

end PaperTools
end
