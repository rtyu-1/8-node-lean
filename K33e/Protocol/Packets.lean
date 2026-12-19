import K33e.Protocol.Finite

/-!
# Packetizing independent uniform messages

A session's input consists of independently sampled bit strings, one for
each route index, including empty strings on unused routes. A receiver
which has learned every packet can decode the full input without error.
-/

noncomputable section

namespace K33e.Protocol

open K33e.Probability
open scoped Classical

variable {V A Ω : Type} {W : Views V A} {X : A → Setoid Ω} {x : A} {z : V}

def Knows (X : A → Setoid Ω) (W : Views V A) (z : V) (x : A) : Prop :=
  ∀ a b, (view X (W z)).r a b → (X x).r a b

theorem knows_of_mem (X : A → Setoid Ω) (h : W z x) : Knows X W z x :=
  fun _ _ hab => hab x h

theorem Knows.receive (h : Knows X W z x) (m : Send V A ℝ) :
    Knows X (Protocol.receive W m) z x :=
  fun a b hab => h a b (fun i hi => hab i (.inl hi))

theorem Knows.finish (h : Knows X W z x) (es : List (Send V A ℝ)) :
    Knows X (Protocol.finish W es) z x := by
  induction es generalizing W with
  | nil => exact h
  | cons m ms ih => exact ih (h.receive m)

theorem finish_append (W : Views V A) (ms ns : List (Send V A ℝ)) :
    finish W (ms ++ ns) = finish (finish W ms) ns := by
  induction ms generalizing W with
  | nil => rfl
  | cons m ms ih => exact ih (receive W m)

variable {edge : V → V → Prop}

theorem Scheduled.append {ms ns : List (Send V A ℝ)} (h : Scheduled X edge W ms)
    (k : Scheduled X edge (finish W ms) ns) : Scheduled X edge W (ms ++ ns) := by
  induction ms generalizing W with
  | nil => exact k
  | cons m ms ih => exact ⟨h.1, ih h.2 k⟩

theorem log_bits (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) / Real.log 2 = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ Law.log_two_pos.ne']

/-- A known binary packet can be forwarded at exactly its length in bits. -/
theorem Knows.forward (h : Knows X W z x) {t : V} (hz : edge z t)
    (k : ℕ) (f : Ω → Fin (2 ^ k)) (hf : X x = Setoid.ker f) :
    Encoded X edge W ⟨z,t,x,k⟩ := by
  have hh : ∀ a b, (view X (W z)).r a b → f a = f b := by
    intro a b hab
    have eq := h a b hab
    rw [hf] at eq
    exact eq
  exact ⟨hz, 2 ^ k, by positivity, (log_bits k).symm,
    Quotient.lift (s := view X (W z)) f hh, hf⟩

theorem Coordinates.decoded [Fintype Ω] [Nonempty Ω] {raw : A → Prop} {B : {x // raw x} → Type}
    [Fintype {x // raw x}] [∀ i, Fintype (B i)] (c : Coordinates X raw B)
    (hx : raw x) (known : Knows X W z x) :
    Decoded (uniform Ω) X x (W z) (Real.log (Fintype.card (B ⟨x,hx⟩)) / Real.log 2) 0 := by
  let i : {x // raw x} := ⟨x,hx⟩
  have : Nonempty (B i) := Nonempty.map (fun a => c.pack a i) inferInstance
  let msg (a : Ω) := Fintype.equivFin (B i) (c.pack a i)
  have eq : X x = Setoid.ker msg := by
    apply Setoid.ext
    intro a b
    change (X x).r a b ↔ msg a = msg b
    exact (c.reads x hx a b).trans (Fintype.equivFin (B i)).injective.eq_iff.symm
  have dec : ∀ a b, (view X (W z)).r a b → msg a = msg b := by
    intro a b hab
    have val := known a b hab
    rw [eq] at val
    exact val
  refine ⟨Fintype.card (B i), Fintype.card_pos, rfl, c.uniformMass x hx, msg, eq,
    Quotient.lift (s := view X (W z)) msg dec, ?_⟩
  simp [Law.error, Quotient.lift_mk, Law.expect_const]

namespace Packets

variable {I : Type}

/-- The raw label of session i uses index none and its packets use some j. -/
abbrev Tag (count : I → ℕ) := (i : I) × Option (Fin (count i))

def label (count : I → ℕ) (i : I) : Tag count := ⟨i, none⟩

def packet {count : I → ℕ} (i : I) (j : Fin (count i)) : Tag count := ⟨i, some j⟩

variable {count : I → ℕ} (width : ∀ i, Fin (count i) → ℕ)

abbrev Body (i : I) := (j : Fin (count i)) → Fin (2 ^ width i j)

def bits (i : I) := ∑ j, (width i j : ℝ)

theorem bits_eq (i : I) :
    bits width i = Real.log (Fintype.card (Body width i)) / Real.log 2 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, log_bits, Nat.cast_sum, bits]

abbrev Sample (sessions : List I) :=
  (a : {x // x ∈ sessions.map (label count)}) → Body width a.val.1

variable (sessions : List I)

def read (i : I) (a : Sample width sessions) : Body width i :=
  if h : label count i ∈ sessions.map (label count) then a ⟨label count i,h⟩
  else fun _ => ⟨0, by positivity⟩

def obs : Tag count → Setoid (Sample width sessions)
  | ⟨i, none⟩ => Setoid.ker (read width sessions i)
  | ⟨i, some j⟩ => Setoid.ker (fun a => read width sessions i a j)

def coordinates : Coordinates (obs width sessions)
    (fun x => x ∈ sessions.map (label count)) (fun x => Body width x.val.1) where
  pack := Equiv.refl _
  reads := by
    intro x hx a b
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    change read width sessions i a = read width sessions i b ↔ _
    have mem : label count i ∈ sessions.map (label count) := List.mem_map_of_mem hi
    simp only [read, dif_pos mem, Equiv.refl_apply]

theorem split {W : Views V (Tag count)} {i : I} {z : V}
    (h : Knows (obs width sessions) W z (label count i)) (j : Fin (count i)) :
    Knows (obs width sessions) W z (packet i j) :=
  fun a b hab => congrFun (show read width sessions i a = read width sessions i b from h a b hab) j

theorem combine {W : Views V (Tag count)} {i : I} {z : V}
    (h : ∀ j : Fin (count i), Knows (obs width sessions) W z (packet i j)) :
    Knows (obs width sessions) W z (label count i) := by
  intro a b hab
  change read width sessions i a = read width sessions i b
  exact funext fun j => h j a b hab

def initial (src : I → V) :=
  start (fun x => x ∈ sessions.map (label count)) (fun x => src x.1)

theorem realized (src dst : I → V) (nd : sessions.Nodup)
    (es : List (Send V (Tag count) ℝ))
    (run : Scheduled (obs width sessions) edge (initial (count := count) sessions src) es)
    (delivered : ∀ i ∈ sessions,
      Knows (obs width sessions) (finish (initial (count := count) sessions src) es)
        (dst i) (label count i)) :
    Realized edge sessions src dst (bits width) (fun _ => 0) es := by
  let Ω := Sample width sessions
  letI : Nonempty Ω := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have inj : Function.Injective (label count) := fun _ _ h => congrArg Sigma.fst h
  refine ⟨Ω, inferInstance, uniform Ω, obs width sessions, label count, [],
    (fun x => src x.1), (fun x => dst x.1), ?_⟩
  simp only [List.append_nil]
  refine ⟨nd.map inj, (coordinates width sessions).productInputs, run, ?_⟩
  intro i hi
  refine ⟨rfl, rfl, ?_⟩
  rw [bits_eq]
  exact (coordinates width sessions).decoded (List.mem_map_of_mem hi) (delivered i hi)

end Packets
end K33e.Protocol
