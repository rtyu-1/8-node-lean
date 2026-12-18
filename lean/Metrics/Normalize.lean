import Metrics.Packet
import Entropy.Principal

/-!
# Exact normalization for the finite entropy certificates

Work on an extension of the original rank. A fresh element in the closure
of the old symbol has rank at most the receiver's conditional increment.
Both endpoint histories retain exactly their original information. Thus
the increment equals the entire rank of the new element. The proof uses
only polymatroid laws and applies to any finite schedule. The new rank
is used for proving inequalities, without a realizability requirement.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Net
open NCC41.ZeroRecovery Principal

namespace Normalization

variable {H : Rank} {s p : Tape} {E D : ℕ → ℕ → Prop} {d : ℕ → ℕ → ℝ}

def Same (H : Rank) (x y : Mask) : Prop := Knows H x y ∧ Knows H y x

private theorem equal {x y : Mask} (h : Same H x y) : H x = H y := by
  have a : H (join x y) = H x := h.1
  rw [← a,join_comm]
  exact h.2

private theorem oldKnows (Y : ℕ → Mask) (c : ℕ → ℝ) (n : ℕ)
    {x y : Mask} (h : Knows H x y) :
    Knows (extendH H Y c n) (pad n x) (pad n y) := by
  unfold Knows
  rw [← pad_join,pad_H,pad_H]
  exact h

private theorem paired (h : Laws H) {x y z t : Mask} (same : Same H x y)
    (enc : Knows H z t) (dec : Knows H (join x t) z) :
    Same H (join x z) (join y t) := by
  constructor
  · apply joinRecovery h (extend h same.1 z)
    rw [join_comm x z]
    exact extend h enc x
  · have k := extend h same.2 t
    apply joinRecovery h k
    apply composeRecovery h _ dec
    apply joinRecovery h k
    rw [join_assoc, join_self]

private theorem diminish (h : Laws H) (m x : Mask) :
    NCC41.ZeroRecovery.cond H m x ≤ H m := by
  have sub := h.diminish m [] x
  rw [zero_join] at sub
  simpa only [NCC41.ZeroRecovery.cond, zero_join, h.zero, sub_zero] using sub

private theorem see_append (P : Packet → Prop) (l r : Tape) :
    see P (l ++ r) = join (see P l) (see P r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, see, see, ih, join_assoc]

private theorem view_snoc (s l : Tape) (a : Packet) (u : ℕ) :
    view s (l ++ [a]) u =
      if touches u a then join (view s l u) a.msg else view s l u := by
  simp only [view,see_append,see,join_zero,← join_assoc]
  split <;> simp only [join_zero]

private theorem snoc (P : Tape → Packet → Prop) {q : Tape} {b : Packet}
    (already : ∀ l a r, q = l ++ a :: r → P l a) (last : P q b) :
    ∀ l a r, q ++ [b] = l ++ a :: r → P l a := by
  intro l a r
  induction r using List.reverseRecOn with
  | nil =>
    intro h
    have x := List.append_inj_left' h rfl
    have y := List.append_inj_right' h rfl
    rw [← x,← (List.cons.inj y).1]
    exact last
  | append_singleton r t _ =>
    intro h
    rw [← List.cons_append, ← List.append_assoc] at h
    exact already l a r (List.append_inj_left' h rfl)

def shifted (n : ℕ) (a : Packet) : Packet := {a with msg := pad n a.msg}

private theorem shifted_see (n : ℕ) (s : Tape) (P : Packet → Prop) :
    see P (s.map (shifted n)) = pad n (see (fun a => P (shifted n a)) s) := by
  induction s with
  | nil => exact (pad_nil _).symm
  | cons a s ih =>
    rw [List.map_cons, see, ih, see, pad_join]
    by_cases ha : P (shifted n a)
    · rw [if_pos ha,if_pos ha]; rfl
    · rw [if_neg ha,if_neg ha,pad_nil]

private theorem shifted_ind (Y : ℕ → Mask) (c : ℕ → ℝ) (n : ℕ) (h : Independent H s) :
    Independent (extendH H Y c n) (s.map (shifted n)) := by
  intro P
  rw [shifted_see, pad_H, h]
  simp only [total, List.map_map, Function.comp_def, shifted, pad_H]

private theorem shifted_cost (Y : ℕ → Mask) (c : ℕ → ℝ) (n : ℕ) :
    cost (extendH H Y c n) d (s.map (shifted n)) = cost H d s := by
  simp only [cost, List.map_map, Function.comp_def, shifted, pad_H]

def atTime (p : Tape) (t : ℕ) : Packet := p[t]?.getD ⟨0,0,[]⟩
def sym (p : Tape) (t : ℕ) := (atTime p t).msg
def pay (H : Rank) (s p : Tape) (t : ℕ) :=
  NCC41.ZeroRecovery.cond H (sym p t) (view s (p.take t) (atTime p t).dst)
def newH (H : Rank) (s p : Tape) : Rank := extendH H (sym p) (pay H s p) p.length
def newS (s p : Tape) := s.map (shifted p.length)

private theorem pay_nn (h : Laws H) (s p : Tape) (t : ℕ) : 0 ≤ pay H s p t :=
  sub_nonneg.mpr (h.mono _ _)

private theorem new_laws (h : Laws H) (s p : Tape) : Laws (newH H s p) :=
  Principal.laws h (pay_nn h s p) (sym p) p.length

private theorem at_eq {l r : Tape} {a : Packet} (e : p = l ++ a :: r) :
    atTime p l.length = a := by
  rw [atTime,e,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem pay_eq {l r : Tape} {a : Packet} (e : p = l ++ a :: r) :
    pay H s p l.length = NCC41.ZeroRecovery.cond H a.msg (view s l a.dst) := by
  rw [pay,sym,at_eq e,e,List.take_left]

private theorem pad_preserved (H : Rank) (s p : Tape) (m : Mask) :
    newH H s p (pad p.length m) = H m := pad_H _ _ _ _ _

private theorem price_le (h : Laws H) {l r : Tape} {a : Packet}
    (e : p = l ++ a :: r) : newH H s p (token l.length) ≤ pay H s p l.length :=
  cheap h _ _ (by rw [e,List.length_append,List.length_cons]; omega)

private theorem encoded (h : Laws H) {l r : Tape} {a : Packet}
    (e : p = l ++ a :: r) :
    Knows (newH H s p) (pad p.length a.msg) (token l.length) := by
  have aux : sym p l.length = a.msg := by rw [sym,at_eq e]
  rw [← aux]
  exact encode h (pay_nn h s p) _ (by rw [e,List.length_append,List.length_cons]; omega)

private theorem decoded (h : Laws H) {l r : Tape} {a : Packet}
    (e : p = l ++ a :: r) :
    Knows (newH H s p) (join (pad p.length (view s l a.dst)) (token l.length))
      (pad p.length a.msg) := by
  have aux : sym p l.length = a.msg := by rw [sym,at_eq e]
  rw [← aux]
  exact decode (Y := sym p) h (pay_nn h s p)
    (by rw [e,List.length_append,List.length_cons]; omega) (by rw [aux,pay_eq e])

def Matches (H : Rank) (s p l q : Tape) : Prop :=
  ∀ u, Same (newH H s p) (pad p.length (view s l u)) (view (newS s p) q u)

def recoded (l : Tape) (a : Packet) : Packet := {a with msg := token l.length}

variable {l r q : Tape} {a : Packet}

private theorem advance (run : Code H s p) (e : p = l ++ a :: r)
    (before : Matches H s p l q) :
    Matches H s p (l ++ [a]) (q ++ [recoded l a]) := by
  intro u
  rw [view_snoc,view_snoc]
  have h := new_laws run.laws s p
  have incident : touches u (recoded l a) = touches u a := rfl
  rw [incident]
  by_cases touch : touches u a
  · rw [if_pos touch,if_pos touch,pad_join]
    apply paired h (before u) (encoded run.laws e)
    rcases touch with hu | hu
    · subst u
      exact extend h (oldKnows _ _ _ (run.send l a r e)) _
    · subst u
      exact decoded run.laws e
  · rw [if_neg touch,if_neg touch]
    exact before u

private theorem increment (run : Code H s p) (e : p = l ++ a :: r)
    (before : Matches H s p l q) :
    NCC41.ZeroRecovery.cond (newH H s p) (token l.length) (view (newS s p) q a.dst) =
      newH H s p (token l.length) := by
  have post := equal (advance run e before a.dst)
  have pre := equal (before a.dst)
  have touched : touches a.dst a := Or.inr rfl
  have touched' : touches a.dst (recoded l a) := Or.inr rfl
  rw [view_snoc,view_snoc,if_pos touched,if_pos touched',pad_preserved] at post
  rw [pad_preserved] at pre
  have ex : NCC41.ZeroRecovery.cond (newH H s p) (token l.length) (view (newS s p) q a.dst)
      = pay H s p l.length := by
    rw [pay_eq e]
    unfold NCC41.ZeroRecovery.cond
    rw [post,pre]
    rfl
  apply le_antisymm (diminish (new_laws run.laws s p) _ _)
  rw [ex]
  exact price_le run.laws e

structure Built (H : Rank) (s p : Tape) (E : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℝ)
    (l q : Tape) : Prop where
  same : Matches H s p l q
  causal : Causal (newH H s p) (newS s p) q
  fresh : Fresh (newH H s p) (newS s p) q
  on : On E q
  cheaper : cost (newH H s p) d q ≤ cost H d l

private theorem start (H : Rank) (s p : Tape) (E : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℝ) :
    Built H s p E d [] [] where
  same := by
    intro u
    simp only [view,newS,see,join_zero,shifted_see,shifted]
    constructor <;> unfold Knows <;> rw [join_self]
  causal := by intro l a r e; simp at e
  fresh := by intro l a r e; simp at e
  on := by intro b hb; simp at hb
  cheaper := by simp [cost]

private theorem step (run : Code H s p) (edges : On E p)
    (nonneg : ∀ u v, E u v → 0 ≤ d u v) (e : p = l ++ a :: r)
    (before : Built H s p E d l q) : Built H s p E d (l ++ [a]) (q ++ [recoded l a]) := by
  have ha := edges a (by rw [e]; simp)
  have h := new_laws run.laws s p
  refine ⟨advance run e before.same,?_,?_,?_,?_⟩
  · apply snoc (fun i b => Knows (newH H s p) (view (newS s p) i b.src) b.msg) before.causal
    exact composeRecovery h (before.same a.src).2
      (composeRecovery h (oldKnows _ _ _ (run.send l a r e)) (encoded run.laws e))
  · exact snoc (fun i b =>
      NCC41.ZeroRecovery.cond (newH H s p) b.msg (view (newS s p) i b.dst) =
        newH H s p b.msg) before.fresh (increment (a := a) run e before.same)
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact before.on b hb
    · rw [List.mem_singleton.mp hb]; exact ha
  · have price : newH H s p (token l.length) ≤ H a.msg := by
      apply le_trans (price_le run.laws e)
      rw [pay_eq e]
      exact diminish run.laws _ _
    simp only [cost, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact add_le_add before.cheaper (mul_le_mul_of_nonneg_left price (nonneg _ _ ha))

private theorem finish (run : Code H s p) (edges : On E p)
    (nonneg : ∀ u v, E u v → 0 ≤ d u v) (e : p = l ++ r)
    (before : Built H s p E d l q) : ∃ q, Built H s p E d p q := by
  induction r generalizing l q with
  | nil =>
    rw [List.append_nil] at e
    subst l
    exact ⟨q,before⟩
  | cons a r ih =>
    exact ih (by rw [List.append_assoc]; exact e) (step run edges nonneg e before)

end Normalization

open Normalization

/-- Replacement by tokens for the finite certificates. Endpoints and prices
are unchanged, and every transmission is fully fresh at the receiver. -/
theorem Code.normalize {H : Rank} {s p : Tape} {E D : ℕ → ℕ → Prop} {d : ℕ → ℕ → ℝ}
    (run : Code H s p) (edges : On E p) (demands : On D s)
    (nonneg : ∀ u v, E u v → 0 ≤ d u v) :
    ∃ H' s' p', Code H' s' p' ∧ Fresh H' s' p' ∧ On E p' ∧ On D s' ∧
      cost H' d s' = cost H d s ∧ cost H' d p' ≤ cost H d p := by
  obtain ⟨q,b⟩ := finish run edges nonneg (List.nil_append p).symm (start H s p E d)
  have h := new_laws run.laws s p
  refine ⟨newH H s p,newS s p,q,⟨h,shifted_ind _ _ _ run.ind,b.causal,?_⟩,
    b.fresh,b.on,?_,shifted_cost _ _ _,b.cheaper⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact composeRecovery h (b.same x.dst).2 (oldKnows _ _ _ (run.read x hx))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact demands x hx

#print axioms Code.normalize

end PaperTools.Net
