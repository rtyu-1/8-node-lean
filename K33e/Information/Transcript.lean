import K33e.Information.Diameter
import K33e.Protocol.Replay

/-!
# The communication-sequence proof of the cost bound (Section IV-B)

Write S for the observed vertices and C for their complement. The views
are updated after *every* transmission, including those not selected.
A send is already determined by the sender's view. Retaining only received
symbols in the view therefore gives the same entropy as a full local record.

RecordsOnSet.lean supplies the total correlation inequality for each S.
This file weights those inequalities and computes the charge of every send.
Disclosing independent inputs gives the matching lower bound.
-/
noncomputable section
namespace K33e.Transcript

open Protocol Entropy
open scoped Classical

variable {V A I : Type} {edge : V → V → Prop} {d : V → V → ℝ}
  {H : (A → Prop) → ℝ} {W : Views V A} {es : List (Send V A ℝ)}
  {nodes : List V} {rows : List (Row V ℝ)} {tax : V → ℝ}

/-- Sum of b_Y for sends with both endpoints in S. -/
def internal (H : (A → Prop) → ℝ) (W : Views V A) :
    List (Send V A ℝ) → State V ℝ
  | [] => fun _ => 0
  | e :: rest => fun C =>
      bit ℝ (¬ C e.sender) * bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) +
      internal H (receive W e) rest C

/-- Sum of b_Y for sends into S from its complement. -/
def incoming (H : (A → Prop) → ℝ) (W : Views V A) :
    List (Send V A ℝ) → State V ℝ
  | [] => fun _ => 0
  | e :: rest => fun C =>
      bit ℝ (C e.sender) * bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) +
      incoming H (receive W e) rest C

private theorem local_step (H : (A → Prop) → ℝ) (W : Views V A) (e : Send V A ℝ)
    (C : Region V) (S : Finset V) (mem : ∀ v, v ∈ S ↔ ¬ C v) :
    (∑ v ∈ S, H (receive W e v)) - (∑ v ∈ S, H (W v)) =
      bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) := by
  have step (z : V) : H (receive W e z) - H (W z) =
      if z = e.receiver then inc H e.label (W e.receiver) else 0 := by
    by_cases hz : z = e.receiver
    · subst z
      have eq : receive W e e.receiver = Protocol.insert e.label (W e.receiver) := by
        funext a
        simp [receive, Protocol.insert, or_comm]
      simp [eq, inc]
    · have eq : receive W e z = W z := by
        funext a
        simp [receive, hz]
      rw [eq, if_neg hz, sub_self]
  rw [← Finset.sum_sub_distrib]
  simp only [step, Finset.sum_ite_eq', mem, bit, ite_mul, one_mul, zero_mul]

/-- Only the communication-sequence inequality for this concrete list of
transmissions and these initial views is used in the weighted proof. -/
def SeqBound (H : (A → Prop) → ℝ) (W : Views V A) (es : List (Send V A ℝ)) : Prop :=
  ∀ (C : Region V) (S : Finset V), (∀ v, v ∈ S ↔ ¬ C v) →
    internal H W es C ≤
      ((∑ v ∈ S, H (finish W es v)) - H (outside (finish W es) C)) -
      ((∑ v ∈ S, H (W v)) - H (outside W C))

/-- Independent inputs give zero initial total correlation. Build the
initial views by inserting the input labels one at a time. -/
theorem initial_sum (h : Shannon H) (empty : H (blank A) = 0)
    {raw : A → Prop} (ind : Independent H raw) (src : A → V)
    (C : Region V) (S : Finset V) (mem : ∀ v, v ∈ S ↔ ¬ C v)
    (xs : List A) (nd : xs.Nodup) (sub : ∀ x ∈ xs, raw x) :
    (∑ z ∈ S, H (start (fun x => x ∈ xs) src z)) =
      H (outside (start (fun x => x ∈ xs) src) C) := by
  induction xs with
  | nil =>
    have localEmpty (z : V) : start (fun x => x ∈ ([] : List A)) src z = blank A := by
      funext x
      simp [start, blank]
    have jointEmpty : outside (start (fun x => x ∈ ([] : List A)) src) C = blank A := by
      funext x
      simp [outside_start, blank]
    simp only [jointEmpty, localEmpty, empty, Finset.sum_const_zero]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hx := sub x List.mem_cons_self
    have sub' : ∀ a ∈ xs, raw a := fun a ha => sub a (List.mem_cons_of_mem _ ha)
    let W := start (fun a => a ∈ xs) src
    let e : Send V A ℝ := ⟨src x, src x, x, 0⟩
    have add : start (fun a => a ∈ x :: xs) src = receive W e := by
      funext z a
      simp only [start, receive, W, e, List.mem_cons]
      apply propext
      grind
    rw [add]
    have prev : (∑ z ∈ S, H (W z)) = H (outside W C) := ih tail sub'
    have step := local_step H W e C S mem
    rw [prev] at step
    by_cases hv : C e.receiver
    · rw [outside_unchanged W e hv]
      simp only [bit, if_neg (show ¬ ¬ C e.receiver from fun n => n hv), zero_mul] at step
      exact sub_eq_zero.mp step
    · rw [outside_receive W e hv]
      have localFresh : inc H e.label (W e.receiver) = inc H x (blank A) :=
        ind.fresh h hx (fun a ha => sub' a ha.1) (fun ha => fresh ha.1)
      have jointFresh : inc H e.label (outside W C) = inc H x (blank A) :=
        ind.fresh h hx (by
          rintro a ⟨z, _, ha⟩
          exact sub' a ha.1) (by
          rintro ⟨z, _, ha⟩
          exact fresh ha.1)
      simp only [bit, if_pos hv, one_mul, localFresh, ← jointFresh] at step
      unfold inc at step
      linarith only [step]

/-- Local chain rule. The increase in the sum of the individual entropies
is exactly the sum of internal and incoming innovations. -/
theorem local_chain (H : (A → Prop) → ℝ) (W : Views V A) (es : List (Send V A ℝ))
    (C : Region V) (S : Finset V) (mem : ∀ v, v ∈ S ↔ ¬ C v) :
    (∑ v ∈ S, H (finish W es v)) - (∑ v ∈ S, H (W v)) =
      internal H W es C + incoming H W es C := by
  induction es generalizing W with
  | nil => simp [internal, incoming, finish]
  | cons e es ih =>
    have step := local_step H W e C S mem
    have tail := ih (receive W e)
    have split :
        bit ℝ (¬ C e.sender) * bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) +
        bit ℝ (C e.sender) * bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) =
        bit ℝ (¬ C e.receiver) * inc H e.label (W e.receiver) := by
      by_cases hu : C e.sender <;> simp [bit, hu]
    simp only [internal, incoming, finish]
    linarith only [step, tail, split]

/-- Subtract the communication-sequence inequality from the local chain
rule, before applying any weights. -/
theorem joint_entropy_le (seq : SeqBound H W es)
    (all : ∀ v, v ∈ nodes) (C : Region V) :
    H (outside (finish W es) C) - H (outside W C) ≤ incoming H W es C := by
  let S := nodes.toFinset.filter (fun z => ¬ C z)
  have mem (z : V) : z ∈ S ↔ ¬ C z := by simp [S, all z]
  linarith only [seq C S mem, local_chain H W es C S mem]

/-- At a single vertex the corresponding estimate is an equality. -/
theorem singleton_entropy (h : Shannon H) (run : Causal H edge W es) (z : V) :
    H (outside (finish W es) (except z)) - H (outside W (except z)) =
      incoming H W es (except z) := by
  induction es generalizing W with
  | nil => simp [incoming, finish]
  | cons e es ih =>
    have step := transmit_local h run.1 (blank A) (fun _ => z) z
    rw [state_blank, state_blank] at step
    have hu : except z e.sender = (z ≠ e.sender) := propext ne_comm
    have hv : (¬ except z e.receiver) = (z = e.receiver) := by simp [except, eq_comm]
    simp only [incoming, finish, hu, hv]
    linarith only [step, ih run.2]

private theorem potential_diff (nodes : List V) (rows : List (Row V ℝ)) (tax : V → ℝ)
    (f g : State V ℝ) :
    potential nodes rows tax f - potential nodes rows tax g =
      potential nodes rows tax (fun C => f C - g C) := by
  exact Entropy.delta (nodes := nodes) (rows := rows) (tax := tax) f g
    (fun a => a.1 * (f (region a) - g (region a)))
    (fun z => tax z * (f (except z) - g (except z))) (fun _ => rfl) (fun _ => rfl)

/-- The positive rows are bounded by the incoming innovations. The
singleton rows are exact, so their signed corrections are preserved. -/
theorem weighted_transcript (h : Shannon H) (c : Certificate nodes rows tax edge d)
    (all : ∀ v, v ∈ nodes) (run : Causal H edge W es) (seq : SeqBound H W es)
    (raw : A → Prop) (src : A → V) :
    potential nodes rows tax (state H raw src (finish W es) (blank A)) -
      potential nodes rows tax (state H raw src W (blank A)) ≤
      potential nodes rows tax (incoming H W es) := by
  rw [potential_diff]
  unfold potential
  apply sub_le_sub
  · apply Layers.mono
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (c.weights a ha)
    simp only [state_blank]
    linarith only [joint_entropy_le seq all (region a)]
  · apply le_of_eq
    apply Layers.eq
    intro z _
    simp only [state_blank, ← singleton_entropy h run z]
    ring

/-- After summing the rows, the coefficient of each b_Y equals the edge
length by the tightness equation. -/
theorem incoming_cost (h : Shannon H) (c : Certificate nodes rows tax edge d)
    (run : Causal H edge W es) :
    potential nodes rows tax (incoming H W es) ≤ (es.map (charge d)).sum := by
  induction es generalizing W with
  | nil =>
    have zero := potential_diff nodes rows tax (fun _ => 0) (fun _ => 0)
    simp only [sub_self] at zero
    simp only [incoming, List.map_nil, List.sum_nil]
    exact le_of_eq zero.symm
  | cons e es ih =>
    let b := inc H e.label (W e.receiver)
    let col : Row V ℝ → ℝ := fun a =>
      weight e.sender a * bit ℝ (hit a (fun z => z = e.receiver))
    let corr : V → ℝ := fun z => debit tax e.sender z * bit ℝ (z = e.receiver)
    have step : potential nodes rows tax (incoming H W (e :: es)) -
        potential nodes rows tax (incoming H (receive W e) es) =
        Layers.total rows (fun a => col a * b) - Layers.total nodes (fun z => corr z * b) := by
      apply Entropy.delta
      · intro a
        have same : hit a (fun z => z = e.receiver) = (¬ region a e.receiver) := by
          simp [hit, region]
        simp only [incoming, add_sub_cancel_right, col, weight, same, b, mul_assoc]
      · intro z
        have hu : except z e.sender = (z ≠ e.sender) := propext ne_comm
        have hv : (¬ except z e.receiver) = (z = e.receiver) := by simp [except, eq_comm]
        simp only [incoming, add_sub_cancel_right, corr, debit, hu, hv, b, mul_assoc]
    rw [Layers.scale, Layers.scale, ← sub_mul] at step
    have tight : Layers.total rows col - Layers.total nodes corr = d e.sender e.receiver :=
      c.tight _ _ run.1.physical
    rw [tight] at step
    have le : b ≤ e.cost := (h.inc_le _ _).trans run.1.alphabet
    have price := mul_le_mul_of_nonneg_left le (c.nonneg e.sender e.receiver)
    rw [List.map_cons, List.sum_cons, charge]
    linarith only [step, price, ih run.2]

/-- The transmission bound uses the communication-sequence inequality.
Revealing independent inputs in order gives the complementary lower bound. -/
theorem finite_block_of_sequence (h : Shannon H) (c : Certificate nodes rows tax edge d)
    (all : ∀ v, v ∈ nodes) (src dst : A → V) (xs : List A) (es : List (Send V A ℝ))
    (nd : xs.Nodup) (ind : Independent H (fun a => a ∈ xs))
    (run : Causal H edge (start (fun a => a ∈ xs) src) es)
    (seq : SeqBound H (start (fun a => a ∈ xs) src) es) :
    (xs.map (demand H src dst (finish (start (fun a => a ∈ xs) src) es) d)).sum ≤
      (es.map (charge d)).sum := by
  have inv := (invariant_start H (fun a => a ∈ xs) src).finish h run
  have up := weighted_transcript h c all run seq (fun a => a ∈ xs) src
  rw [state_start] at up
  have down := disclose_total (P := blank A) h (Entropy.disclosureBound c) ind inv dst xs nd
    (fun _ => ⟨Or.inr, fun ha => ha.elim False.elim id⟩) (fun _ _ => id)
  exact down.trans (up.trans (incoming_cost h c run))

end K33e.Transcript
