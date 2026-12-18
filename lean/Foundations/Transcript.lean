import Foundations.Recovery

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-!
# The transcript inequality, without extra logical axioms

Each tape stores an observation and the incident selected symbols seen
so far. A Step is an indexed update on one tape. A Run gives the two
updates for each selected transmission, in chronological order.

The potential keeps the uncertainty left in each observation after its
local tape is known. An arrival spends at least the receiver charge and
a departure spends at least the public increment. The proof only uses
the entropy laws, commutative group identities and order projections.
-/

namespace NCC41.ZeroTranscript
open Lean.Grind Std NCC41.ZeroRecovery
open AddCommMonoid AddCommGroup

structure Tape where
  observation : Mask
  past : Mask

def initial : List Mask → List Tape
  | [] => []
  | x :: xs => ⟨x, []⟩ :: initial xs

def observed : List Tape → Mask
  | [] => []
  | a :: xs => join a.observation (observed xs)

def Covered (p : Mask) : List Tape → Prop
  | [] => True
  | a :: xs => join p a.past = p ∧ Covered p xs

theorem coveredInit (xs : List Mask) : Covered [] (initial xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨rfl, ih⟩

theorem observedInit (xs : List Mask) : observed (initial xs) = union xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (join x) ih

private theorem grow {p : Mask} (y : Mask) {xs : List Tape} (h : Covered p xs) :
    Covered (join p y) xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    refine ⟨?_, ih h.2⟩
    change join (join p y) a.past = join p y
    rw [join_swap, h.1]

variable {M : Type} [AddCommGroup M] [LE M] [IsLinearOrder M]
   [OrderedAdd M] {H : Mask → M} {z : Mask}

def remaining (H : Mask → M) (z : Mask) : List Tape → M
  | [] => 0
  | a :: xs => cond H a.observation (join z a.past) + remaining H z xs

def charge (H : Mask → M) (z : Mask) (e : Event) := cond H e.symbol (join z e.view)

def total (H : Mask → M) (z : Mask) (xs : List Mask) :=
  (xs.map (fun x => cond H x z)).sum - cond H (union xs) z

/-- The index identifies the site, the mask argument records its exact
previous tape, and the observation at this site must determine y given z. -/
inductive Step (H : Mask → M) (z y : Mask) :
    Nat → List Tape → Mask → List Tape → Prop where
  | head {x r : Mask} {xs : List Tape}
      (known : H (join (join z x) y) = H (join z x)) :
      Step H z y 0 (⟨x,r⟩ :: xs) r (⟨x,join r y⟩ :: xs)
  | tail {i : Nat} {xs ys : List Tape} {r : Mask} (a : Tape)
      (step : Step H z y i xs r ys) :
      Step H z y (i+1) (a :: xs) r (a :: ys)

/-- Positions in the event give the sender and receiver indices.
The actual receiver view determines its previous selected tape.
No restriction is placed on the information in the common variable. -/
inductive Run (H : Mask → M) (z : Mask) : List Tape → List Event → Prop where
  | done (xs : List Tape) : Run H z xs []
  | more {xs ys ws : List Tape} {e : Event} {es : List Event} {a b : Mask}
      (different : e.sender ≠ e.receiver)
      (send : Step H z e.symbol e.sender xs a ys)
      (receive : Step H z e.symbol e.receiver ys b ws)
      (view : H (join (join z e.view) b) = H (join z e.view))
      (rest : Run H z ws es) : Run H z xs (e :: es)

def Valid (H : Mask → M) (z : Mask) (xs : List Mask) (es : List Event) :=
  Run H z (initial xs) es

section Arithmetic
omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem telescope (a b c : M) : (b - a) + (c - b) = c - a := by
  rw [add_comm, sub_eq_add_neg c b, sub_eq_add_neg b a,
    add_assoc c, ← add_assoc (-b), neg_add_cancel, zero_add, sub_eq_add_neg]

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem chain (H : Mask → M) (p x y : Mask) :
    cond H (join x y) p = cond H x p + cond H y (join p x) := by
  unfold ZeroRecovery.cond
  rw [telescope, join_assoc]

private theorem plus {a b c d : M} (h : a ≤ b) (k : c ≤ d) :
    a + c ≤ b + d :=
  le_trans ((OrderedAdd.add_le_left_iff c).mp h) (addL b k)

private theorem monoCond (laws : Laws H) (p x y : Mask) :
    cond H x p ≤ cond H (join x y) p := by
  unfold ZeroRecovery.cond
  rw [← join_assoc, sub_eq_add_neg, sub_eq_add_neg]
  exact (OrderedAdd.add_le_left_iff _).mp (laws.mono _ _)

private theorem recoverCond (laws : Laws H) {v b : Mask}
    (h : H (join (join z v) b) = H (join z v)) (y : Mask) :
    cond H y (join z v) ≤ cond H y (join z b) := by
  have h₁ := laws.diminish y (join z b) v
  have h₂ := extend laws h y
  rw [join_swap (join z v) y b] at h₂
  unfold ZeroRecovery.cond at h₁ ⊢
  rw [join_swap z b v, h₂, h] at h₁
  exact h₁

end Arithmetic

section SingleUpdate
variable {i : Nat} {xs ys : List Tape} {y r : Mask}

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem Step.same (h : Step H z y i xs r ys) :
    observed xs = observed ys := by
  induction h with
  | head => rfl
  | tail a _ ih => exact congrArg (join a.observation) ih

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem Step.contained (h : Step H z y i xs r ys) {p : Mask} (cv : Covered p xs) :
    join p r = p := by
  induction h with
  | head => exact cv.1
  | tail _ _ ih => exact ih cv.2

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem Step.update (h : Step H z y i xs r ys) {p : Mask} (cv : Covered p xs) :
    Covered (join p y) ys := by
  induction h with
  | @head x r ts _ =>
    refine ⟨?_,grow y cv.2⟩
    change join (join p y) (join r y) = join p y
    rw [← join_assoc, join_swap p y r, cv.1, join_assoc, join_self]
  | tail a _ ih =>
    have bigger := grow y cv
    exact ⟨bigger.1, ih cv.2⟩

theorem Step.spent (laws : Laws H) (h : Step H z y i xs r ys) :
    remaining H z xs = cond H y (join z r) + remaining H z ys := by
  induction h with
  | @head x r ts known =>
    have det := extend laws known r
    rw [join_swap z x r] at det
    have eq : cond H x (join z r) = cond H y (join z r) +
        cond H x (join z (join r y)) := by
      rw [← join_assoc z r y, ← chain, join_comm y x]
      unfold ZeroRecovery.cond
      rw [← join_assoc (join z r) x y, det]
    change cond H x (join z r) + remaining H z ts =
      cond H y (join z r) + (cond H x (join z (join r y)) + remaining H z ts)
    rw [eq, add_assoc]
  | @tail i xs ys r a _ ih =>
    change cond H a.observation (join z a.past) + remaining H z xs =
      cond H y (join z r) + (cond H a.observation (join z a.past) + remaining H z ys)
    rw [ih, add_left_comm]

end SingleUpdate

theorem residual (laws : Laws H) {p : Mask} {xs : List Tape} (cv : Covered p xs) :
    cond H (observed xs) (join z p) ≤ remaining H z xs := by
  induction xs with
  | nil =>
    change H (join (join z p) []) - H (join z p) ≤ 0
    rw [join_zero, sub_self]
    exact IsPreorder.le_refl _
  | cons a xs ih =>
    change cond H (join a.observation (observed xs)) (join z p) ≤
      cond H a.observation (join z a.past) + remaining H z xs
    rw [chain]
    have loc : H (join (join z p) a.past) = H (join z p) := by
      rw [join_assoc, cv.1]
    exact plus (recoverCond laws loc _)
      (le_trans (laws.diminish _ _ _) (ih cv.2))

/-- The public tape p contains all earlier selected transmissions, so
every sender sees only a subrecord of p. Its entropy increment covers
the public increment. Every receiver sees at least its own tape. -/
theorem propagate (laws : Laws H) {xs : List Tape} {es : List Event}
    (run : Run H z xs es) {p : Mask} (cv : Covered p xs) :
    cond H (observed xs) (join z p) + (es.map (charge H z)).sum ≤
      remaining H z xs := by
  induction run generalizing p with
  | done xs =>
    rw [List.map_nil, List.sum_nil, add_zero]
    exact residual laws cv
  | @more xs ys ws e es a b _ send receive view rest ih =>
    have covered : H (join (join z p) a) = H (join z p) := by
      rw [join_assoc, send.contained cv]
    have sender := recoverCond laws covered e.symbol
    have receiver := recoverCond laws view e.symbol
    have cv' := receive.update (send.update cv)
    rw [join_assoc p, join_self] at cv'
    have tail := ih cv'
    have joint : cond H (observed xs) (join z p) ≤
        cond H e.symbol (join z p) +
          cond H (observed ws) (join z (join p e.symbol)) := by
      rw [send.same, receive.same, ← join_assoc z p e.symbol,
        ← chain, join_comm e.symbol (observed ws)]
      exact monoCond laws _ _ _
    rw [List.map_cons, List.sum_cons, send.spent laws, receive.spent laws]
    have first := (OrderedAdd.add_le_left_iff (charge H z e + (es.map (charge H z)).sum)).mp joint
    rw [add_assoc (cond H e.symbol (join z p)),
      add_left_comm (cond H (observed ws) (join z (join p e.symbol))) (charge H z e)] at first
    exact le_trans first (plus sender (plus receiver tail))

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem remainingInit (H : Mask → M) (z : Mask) (xs : List Mask) :
    remaining H z (initial xs) = (xs.map (fun x => cond H x z)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cond H x (join z []) + remaining H z (initial xs) = _
    rw [join_zero, ih, List.map_cons, List.sum_cons]

/-- Lemma (records). Arbitrary observations and common conditioning,
with the exact chronological sublist selected by the protocol. -/
theorem records (laws : Laws H) {xs : List Mask} {es : List Event}
    (ready : Valid H z xs es) :
    (es.map (charge H z)).sum ≤ total H z xs := by
  have h := propagate laws ready (coveredInit xs)
  rw [observedInit, join_zero, remainingInit, add_comm] at h
  apply (OrderedAdd.add_le_left_iff (cond H (union xs) z)).mpr
  unfold total
  rw [sub_add_cancel]
  exact h

#print axioms Step.spent
#print axioms residual
#print axioms propagate
#print axioms records

end NCC41.ZeroTranscript
