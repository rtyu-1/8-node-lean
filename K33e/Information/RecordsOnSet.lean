import K33e.Information.Records
import K33e.Information.Transcript

/-!
# Applying the general communication-sequence inequality

The records theorem uses equivalence relations for observations and records
each transmission at both endpoints. A scheduled protocol stores only
received symbols. The sender can compute the symbol before it is sent, so
these conventions induce exactly the same observations. A self-loop has no
innovation and can be omitted from the list of records.
-/
noncomputable section
namespace K33e.Transcript
open Probability Protocol PaperTools.Transcript
open scoped Classical

namespace Bridge
variable {Ω A V : Type} {edge : V → V → Prop} {W : Views V A} {es : List (Send V A ℝ)}
  {e : Send V A ℝ}

def signal (s : Setoid Ω) : Signal Ω := ⟨s.r, s.iseqv⟩

theorem ext {x y : Signal Ω} (h : ∀ a b, x.rel a b ↔ y.rel a b) : x = y := by
  cases x
  cases y
  congr 1
  exact funext fun a => funext fun b => propext (h a b)

def trivialObs (Ω : Type) : Signal Ω := read (fun _ : Ω => ())

theorem join_trivial (x : Signal Ω) :
    PaperTools.Transcript.join x (trivialObs Ω) = x :=
  ext fun _ _ => ⟨And.left, fun h => ⟨h, rfl⟩⟩

def records (X : A → Setoid Ω) (W : Views V A) (v : V) := signal (view X (W v))

def observed (X : A → Setoid Ω) (W : Views V A) (C : Region V) (v : V) :=
  if ¬ C v then records X W v else trivialObs Ω

theorem all_records [Fintype V] (X : A → Setoid Ω) (W : Views V A) (C : Region V) :
    bundle (observed X W C) Finset.univ = signal (view X (outside W C)) := by
  apply ext
  intro a b
  constructor
  · rintro h i ⟨v, hv, hi⟩
    have p := h v (Finset.mem_univ v)
    rw [observed, if_pos hv] at p
    exact p i hi
  · intro h v _
    by_cases hv : ¬ C v
    · rw [observed, if_pos hv]
      exact fun i hi => h i ⟨v, hv, hi⟩
    · rw [observed, if_neg hv]
      rfl

variable {X : A → Setoid Ω}

theorem known_sender (enc : Encoded X edge W e) : Knows X W e.sender e.label := by
  obtain ⟨_, _, _, _, encode, he⟩ := enc
  intro a b h
  rw [he]
  exact congrArg encode (Quotient.sound h)

theorem stayed (kn : Knows X W e.sender e.label) (loop : e.sender = e.receiver) :
    records X (receive W e) = records X W := by
  funext v
  apply ext
  intro a b
  constructor
  · exact fun h i hi => h i (.inl hi)
  · rintro h i (hi | ⟨rfl, rfl⟩)
    · exact h i hi
    · rw [loop] at kn
      exact kn a b h

theorem recorded (kn : Knows X W e.sender e.label)
    (t : Event V Ω) (start : t.sender = e.sender) (stop : t.receiver = e.receiver)
    (sym : payload t = signal (X e.label)) :
    advance (records X W) t = records X (receive W e) := by
  funext v
  rw [advance, start, stop, sym]
  by_cases hv : v = e.sender ∨ v = e.receiver
  · rw [if_pos hv]
    apply ext
    intro a b
    constructor
    · rintro ⟨label, old⟩ i (hi | ⟨_, rfl⟩)
      · exact old i hi
      · exact label
    · intro h
      have old : (view X (W v)).r a b := fun i hi => h i (.inl hi)
      refine ⟨?_, old⟩
      rcases hv with rfl | rfl
      · exact kn a b old
      · exact h _ (.inr ⟨rfl, rfl⟩)
  · rw [if_neg hv]
    apply ext
    intro a b
    constructor
    · rintro h i (hi | ⟨hv', _⟩)
      · exact h i hi
      · exact (hv (.inr hv')).elim
    · exact fun h i hi => h i (.inl hi)

variable [Fintype Ω] (D : Law Ω)

def bits (x : Signal Ω) := D.entropy ⟨x.rel, x.equiv⟩

theorem rules : EntropyRules (bits D) where
  mono x y ref := D.entropy_mono (X := ⟨x.rel, x.equiv⟩) (Y := ⟨y.rel, y.equiv⟩) ref
  drop x y z ref := D.diminishing ⟨x.rel, x.equiv⟩ ⟨y.rel, y.equiv⟩ ⟨z.rel, z.equiv⟩ ref

theorem bits_trivial : bits D (trivialObs Ω) = 0 := by
  have m (a : Ω) : D.mass ⟨(trivialObs Ω).rel, (trivialObs Ω).equiv⟩ a = 1 := by
    have h : ∀ b, (trivialObs Ω).rel a b := fun _ => rfl
    change D.expect (fun b => if (trivialObs Ω).rel a b then 1 else 0) = 1
    simp only [h, if_true, D.expect_const]
  rw [bits, Law.entropy]
  simp only [m, Real.log_one, neg_zero, D.expect_const, zero_div]

theorem known_of_knows (t : Event V Ω) (sym : payload t = signal (X e.label))
    (C : Region V) (v : V) (hv : ¬ C v) (kn : Knows X W v e.label) :
    given (bits D) (payload t) (PaperTools.Transcript.join (observed X W C v) (trivialObs Ω)) = 0 := by
  rw [join_trivial, observed, if_pos hv, given, sym]
  exact sub_eq_zero.mpr ((rules D).eq fun a b => ⟨And.right, fun h => ⟨kn a b h, h⟩⟩)

/-- In the event sequence all non-loop sends are recorded. The selected
ones are precisely those whose two endpoints lie in the specified set. -/
theorem encode (run : Scheduled X edge W es) (C : Region V) :
    ∃ ts : List (Event V Ω),
      PaperTools.Transcript.incoming (bits D) ts (records X W) = internal (D.H X) W es C ∧
      ∀ t ∈ ts, t.selected = true →
        Known (bits D) (observed X (finish W es) C) (trivialObs Ω) t := by
  induction es generalizing W with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨ts, eq, recover⟩ := ih run.2
    have kn := known_sender run.1
    by_cases loop : e.sender = e.receiver
    · refine ⟨ts, ?_, recover⟩
      have zero := run.1.causal D
      rw [loop] at zero
      rw [stayed kn loop] at eq
      simp only [internal, zero, mul_zero, zero_add, eq]
    obtain ⟨_, n, _, _, send, hs⟩ := run.1
    let t : Event V Ω := ⟨e.sender, e.receiver, loop, Fin n,
      fun a => send (Quotient.mk _ a), decide (¬ C e.sender ∧ ¬ C e.receiver)⟩
    have sym : payload t = signal (X e.label) := by rw [hs]; rfl
    refine ⟨t :: ts, ?_, ?_⟩
    · rw [PaperTools.Transcript.incoming, recorded kn t rfl rfl sym, eq, internal]
      have gain : given (bits D) (payload t) (records X W t.receiver) =
          inc (D.H X) e.label (W e.receiver) := by
        rw [sym, D.inc_eq]
        rfl
      rw [gain]
      by_cases hu : C e.sender <;> by_cases hv : C e.receiver <;> simp [t, bit, hu, hv]
    · intro f hf selected
      rcases List.mem_cons.mp hf with rfl | hf
      · have hs' : ¬ C e.sender ∧ ¬ C e.receiver := of_decide_eq_true selected
        intro v hv
        change v = e.sender ∨ v = e.receiver at hv
        rcases hv with rfl | rfl
        · exact known_of_knows D _ sym C _ hs'.1 ((kn.receive e).finish es)
        · have receiver : Knows X (receive W e) e.receiver e.label :=
            knows_of_mem X (.inr ⟨rfl, rfl⟩)
          exact known_of_knows D _ sym C _ hs'.2 (receiver.finish es)
      · exact recover f hf selected

end Bridge

open Bridge in
/-- Equation (8) follows from the general records theorem with
constant conditioning and observations outside the set fixed to a constant. -/
theorem records_on_set {Ω A V : Type} [Fintype Ω] [Fintype V] (D : Law Ω)
    (X : A → Setoid Ω) {edge : V → V → Prop} {W : Views V A} {es : List (Send V A ℝ)}
    (run : Scheduled X edge W es) (C : Region V) (S : Finset V)
    (mem : ∀ v, v ∈ S ↔ ¬ C v) :
    internal (D.H X) W es C ≤
      (∑ v ∈ S, D.H X (finish W es v)) - D.H X (outside (finish W es) C) := by
  obtain ⟨ts, eq, recover⟩ := Bridge.encode D run C
  have h := by_entropy (rules D) _ (records X W) _ ts recover
  have sel : Finset.univ.filter (fun v => ¬ C v) = S := by ext v; simp [mem]
  have weight (v : V) : bits D (observed X (finish W es) C v) =
      if ¬ C v then D.H X (finish W es v) else 0 := by
    by_cases hv : ¬ C v
    · rw [observed, if_pos hv, if_pos hv]
      rfl
    · rw [observed, if_neg hv, if_neg hv, bits_trivial]
  simp only [given, join_trivial, bits_trivial, sub_zero, eq, all_records, weight,
    ← Finset.sum_filter, sel] at h
  exact h

end K33e.Transcript
