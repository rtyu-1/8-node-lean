import Foundations.RealSetup
import Entropy.Shannon

/-! A mask denotes the joint observation of the selected random variables. -/
noncomputable section

namespace PaperTools
open NCC41.ZeroRecovery

variable {Ω : Type}

def agree (v : Nat → Ω → Nat) : Mask → Ω → Ω → Prop
  | [], _, _ => True
  | b :: l, x, y => (b = true → v 0 x = v 0 y) ∧ agree (fun i => v (i+1)) l x y

theorem agree_empty (v : Nat → Ω → Nat) (a b : Ω) : agree v [] a b := by trivial

theorem agree_equiv (v : Nat → Ω → Nat) (m : Mask) : Equivalence (agree v m) := by
  induction m generalizing v with
  | nil => exact ⟨fun _ => True.intro, fun _ => True.intro, fun _ _ => True.intro⟩
  | cons b m ih =>
    have t := ih (fun i => v (i+1))
    constructor
    · exact fun a => ⟨fun _ => rfl, t.refl a⟩
    · exact fun h => ⟨fun hb => (h.1 hb).symm, t.symm h.2⟩
    · exact fun h k => ⟨fun hb => (h.1 hb).trans (k.1 hb), t.trans h.2 k.2⟩

theorem agree_join (v : Nat → Ω → Nat) (m x : Mask) (a b : Ω) :
    agree v (join m x) a b ↔ agree v m a b ∧ agree v x a b := by
  induction m generalizing v x with
  | nil => simp [join, agree]
  | cons i l ih =>
    cases x with
    | nil => simp [agree, join_zero]
    | cons j xs =>
      simp only [join, agree, ih, Bool.or_eq_true]
      tauto

variable [Fintype Ω] (μ : Law Ω) (v : Nat → Ω → Nat)

def ent (m : Mask) : ℝ := H μ (agree v m)

theorem ent_join (m x : Mask) :
    ent μ v (join m x) = H μ (fun a b => agree v m a b ∧ agree v x a b) :=
  H_congr μ (agree_join v m x)

theorem ent_known {m x : Mask} (h : ∀ a b, agree v m a b → agree v x a b) :
    ent μ v (join m x) = ent μ v m := by
  apply H_congr
  intro a b
  rw [agree_join]
  exact ⟨And.left, fun e => ⟨e, h a b e⟩⟩

theorem ent_laws : Laws (ent μ v) where
  zero := H_zero μ
  mono z x := H_mono μ (agree_equiv v _) (fun a b h => ((agree_join v z x a b).mp h).1)
  diminish x z w := by
    have triple : ent μ v (join x (join z w)) =
        H μ (fun a b => agree v x a b ∧ (agree v z a b ∧ agree v w a b)) := by
      apply H_congr
      intro a b
      rw [agree_join, agree_join]
    unfold NCC41.ZeroRecovery.cond
    rw [join_comm (join z w) x, join_comm z x, triple, ent_join μ v z w, ent_join μ v x z]
    exact H_diminish μ (agree_equiv v x) (agree_equiv v z) (agree_equiv v w)

#print axioms ent_laws
#print axioms ent_known
end PaperTools
