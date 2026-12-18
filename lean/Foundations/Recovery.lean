import Std

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-!
Constructive finite bit masks for the transcript inequalities. A list
stores bits from low to high. A missing bit is false. The operation
extends the shorter operand, so no quotient of representations is used.
-/

namespace NCC41.ZeroRecovery
open Lean.Grind Std
open AddCommMonoid AddCommGroup

abbrev Mask := List Bool

def join : Mask → Mask → Mask
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a || b) :: join as bs

theorem zero_join (a : Mask) : join [] a = a := rfl

theorem join_zero (a : Mask) : join a [] = a := by
  cases a <;> rfl

theorem join_comm (a b : Mask) : join a b = join b a := by
  induction a generalizing b with
  | nil => exact (join_zero b).symm
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change (x || y) :: join xs ys = (y || x) :: join ys xs
      rw [ih ys]
      cases x <;> cases y <;> rfl

theorem join_self (a : Mask) : join a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (x || x) :: join xs xs = x :: xs
    rw [ih]
    cases x <;> rfl

theorem join_assoc (a b c : Mask) :
    join (join a b) c = join a (join b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        change ((x || y) || z) :: join (join xs ys) zs =
          (x || (y || z)) :: join xs (join ys zs)
        rw [ih ys zs]
        cases x <;> rfl

theorem join_swap (p a b : Mask) :
    join (join p a) b = join (join p b) a := by
  rw [join_assoc, join_comm a b, ← join_assoc]

def union : List Mask → Mask
  | [] => []
  | a :: l => join a (union l)

structure Event where
  sender : Nat
  receiver : Nat
  symbol : Mask
  view : Mask

variable {M : Type} [AddCommGroup M] [LE M] [IsLinearOrder M]
  [OrderedAdd M] {H : Mask → M}

def cond (H : Mask → M) (x z : Mask) : M := H (join z x) - H z

structure Laws (H : Mask → M) : Prop where
  zero : H [] = 0
  mono : ∀ z x, H z ≤ H (join z x)
  diminish : ∀ x z w, cond H x (join z w) ≤ cond H x z

theorem addL (a : M) {b c : M} (h : b ≤ c) : a + b ≤ a + c := by
  rw [add_comm a b,add_comm a c]
  exact (OrderedAdd.add_le_left_iff a).mp h

theorem sub_swap {a b c d : M} (e : a - b ≤ c - d) : a + d ≤ c + b := by
  have h := (OrderedAdd.add_le_left_iff (b+d)).mp e
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc a (-b),
    ← add_assoc (-b),neg_add_cancel,zero_add,add_comm b d,
    add_assoc c (-d),← add_assoc (-d),neg_add_cancel,zero_add] at h
  exact h

theorem extend (laws : Laws H) {p y : Mask}
    (hy : H (join p y) = H p) (q : Mask) :
    H (join (join p q) y) = H (join p q) := by
  have h := sub_swap (laws.diminish y p q)
  rw [hy,add_comm (H p) (H (join p q))] at h
  exact le_antisymm ((OrderedAdd.add_le_left_iff _).mpr h) (laws.mono _ _)

theorem joinRecovery (laws : Laws H) {p x y : Mask}
    (hx : H (join p x) = H p) (hy : H (join p y) = H p) :
    H (join p (join x y)) = H p := by
  rw [← join_assoc,extend laws hy x,hx]

theorem composeRecovery (laws : Laws H) {q x y : Mask}
    (hx : H (join q x) = H q) (hy : H (join x y) = H x) :
    H (join q y) = H q := by
  have h := extend laws hy q
  rw [join_comm x q,hx] at h
  have hi := laws.mono (join q y) x
  rw [join_swap q y x,h] at hi
  exact le_antisymm hi (laws.mono q y)

/-- Conditional independence of the two private inputs given the public prefix. -/
def Split (H : Mask → M) (p a b : Mask) : Prop :=
  H (join p a) + H (join p b) = H p + H (join (join p a) b)

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem Split.symm {q a b : Mask} (h : Split H q a b) : Split H q b a := by
  unfold Split
  rw [join_swap q b a,add_comm (H (join q b))]
  exact h

/-- Every deterministic send preserves the rectangularity of the input law. -/
theorem Split.send (laws : Laws H) {q a b y : Mask} (h : Split H q a b)
    (send : H (join (join q a) y) = H (join q a)) :
    Split H (join q y) a b := by
  unfold Split at h ⊢
  apply le_antisymm
  · have upper := sub_swap (laws.diminish b q y)
    have hA : H (join (join q y) a) = H (join q a) := by
      rw [join_swap,send]
    have hAB : H (join (join (join q y) a) b) = H (join (join q a) b) := by
      rw [join_swap q y a, join_swap (join q a) y b, extend laws send b]
    rw [hA,hAB]
    apply (OrderedAdd.add_le_left_iff (H q)).mpr
    rw [add_assoc (H (join q a))]
    have raised := addL (H (join q a)) upper
    rw [← add_assoc (H (join q a)) (H (join q b)),h,add_comm (H q) (H (join (join q a) b)),
      add_assoc (H (join (join q a) b)) (H q),add_comm (H q) (H (join q y)),
      ← add_assoc (H (join (join q a) b)) (H (join q y)),
      add_comm (H (join (join q a) b)) (H (join q y))]
      at raised
    exact raised
  · have lower := sub_swap (laws.diminish b (join q y) a)
    rw [add_comm (H (join q y)), add_comm (H (join (join q y) a))]
    exact lower

/-- A common local function of the two private observations is public. -/
theorem Split.common (laws : Laws H) {q a b w : Mask} (h : Split H q a b)
    (left : H (join (join q a) w) = H (join q a))
    (right : H (join (join q b) w) = H (join q b)) :
    H (join q w) = H q := by
  have lower := sub_swap (laws.diminish b (join q w) a)
  unfold Split at h
  rw [join_swap q w a,join_swap (join q a) w b,extend laws left b,
    join_swap q w b,right,left,add_comm (H (join q b)),h,
    add_comm (H (join (join q a) b))] at lower
  exact le_antisymm ((OrderedAdd.add_le_left_iff _).mpr lower) (laws.mono q w)

inductive CutRun (H : Mask → M) (a b : Mask) : Mask → Mask → List Event → Prop where
  | done (p : Mask) : CutRun H a b p p []
  | left {p q y : Mask} {es : List Event}
      (send : H (join (join p a) y) = H (join p a))
      (tail : CutRun H a b (join p y) q es) :
      CutRun H a b p q (⟨0,1,y,join p b⟩ :: es)
  | right {p q y : Mask} {es : List Event}
      (send : H (join (join p b) y) = H (join p b))
      (tail : CutRun H a b (join p y) q es) :
      CutRun H a b p q (⟨1,0,y,join p a⟩ :: es)

/-- A chronological induction. No final-view or prefix independence is assumed. -/
theorem rectangle (laws : Laws H) {a b p q : Mask} {es : List Event}
    (run : CutRun H a b p q es) (indep : Split H p a b) : Split H q a b := by
  induction run with
  | done => exact indep
  | left send _ ih => exact ih (indep.send laws send)
  | right send _ ih => exact ih (indep.symm.send laws send).symm

/-- The crypto inequality. -/
theorem crypto (laws : Laws H) {a b q w : Mask} {es : List Event}
    (run : CutRun H a b [] q es) (indep : Split H [] a b)
    (left : H (join (join q a) w) = H (join q a))
    (right : H (join (join q b) w) = H (join q b)) :
    H (join q w) = H q :=
  (rectangle laws run indep).common laws left right

/-- Recovering all coordinates separately suffices for joint recovery. -/
theorem recoverAll (laws : Laws H) {k : Mask} {dom : List Mask}
    (each : ∀ x ∈ dom, H (join k x) = H k) : H (join k (union dom)) = H k := by
  induction dom with
  | nil => exact congrArg H (join_zero k)
  | cons x xs ih =>
    exact joinRecovery laws (each x List.mem_cons_self)
      (ih (fun t h => each t (List.mem_cons_of_mem _ h)))

/-- The semantic informational dominance inequality. -/
theorem semanticDominance {I : Type} (model : I → Mask → M)
    (k : Mask) (dom : List Mask) (includes : join k (union dom) = union dom)
    (universal : ∀ x ∈ dom, ∀ i, model i (join k x) = model i k)
    (i : I) (laws : Laws (model i)) :
    cond (model i) (union dom) k = 0 ∧ model i (union dom) = model i k := by
  have all := recoverAll laws (k := k) (dom := dom) (fun x hx => universal x hx i)
  apply And.intro
  · unfold cond
    rw [all,sub_eq_add_neg,add_neg_cancel]
  · exact (congrArg (model i) includes.symm).trans all

#print axioms join_assoc
#print axioms join_comm
#print axioms join_self
#print axioms union
#print axioms Laws
#print axioms sub_swap
#print axioms addL
#print axioms extend
#print axioms joinRecovery
#print axioms composeRecovery
#print axioms Split.send
#print axioms Split.common
#print axioms rectangle
#print axioms crypto
#print axioms semanticDominance

end NCC41.ZeroRecovery
