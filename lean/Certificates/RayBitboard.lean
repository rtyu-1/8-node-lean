import Certificates.RayRecovery

/-!
# Packed cut masks

Check the source and edge boards once per metric. For each cut the rows
and columns carry the respective endpoint indicators. Their XOR selects
crossing packets, their intersection internal packets.
-/
noncomputable section
namespace PaperTools.Net.Ray
variable {m : NCC41.Metric}

def supportOK (m : NCC41.Metric) (M E : ℕ) : Bool :=
  (pairs m).all fun (b,u,v) =>
    Nat.ble (u+1) 8 && Nat.ble (v+1) 8 &&
      ((Nat.beq b 0 && M.testBit (8*u+v)) || (Nat.beq b 64 && E.testBit (8*u+v)))

namespace Board

def broadcast (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => broadcast f n ||| ((f n % 256) <<< (8*n))

def packed (M E U : ℕ) : CutMask :=
  let rows := broadcast (fun i => if U.testBit i then 255 else 0) 8
  let cols := broadcast (fun _ => U) 8
  let cr := rows ^^^ cols
  let both := rows &&& cols
  ⟨U, cr &&& M, (cr &&& E) <<< 64, both &&& M, (both &&& E) <<< 64⟩

variable {M E u v : ℕ}

private theorem bit (f : ℕ → ℕ) (n u : ℕ) {v : ℕ} (hv : v < 8) :
    (broadcast f n).testBit (8*u+v) = (decide (u < n) && (f u).testBit v) := by
  induction n with
  | zero => simp [broadcast]
  | succ n ih =>
    rw [broadcast,Nat.testBit_or,Nat.testBit_shiftLeft,ih,
      show 256 = 2^8 from rfl,Nat.testBit_mod_two_pow]
    rcases lt_trichotomy u n with h|h|h
    · have lo : ¬ 8*u+v ≥ 8*n := by omega
      simp [h,lo,Nat.lt_succ_of_lt h]
    · subst u
      simp [hv]
    · have lo : ¬8*u+v-8*n < 8 := by omega
      simp [lo,Nat.not_lt.mpr h.le,Nat.not_lt.mpr h]

private theorem selectors (U : ℕ) (hu : u < 8) (hv : v < 8) :
    (broadcast (fun i => if U.testBit i then 255 else 0) 8).testBit (8*u+v) = U.testBit u ∧
    (broadcast (fun _ => U) 8).testBit (8*u+v) = U.testBit v := by
  rw [bit _ _ _ hv,bit _ _ _ hv]
  have h : Nat.testBit 255 v = true := by
    rw [show 255 = 2^8-1 from rfl,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  cases U.testBit u <;> simp [hu,h]

private theorem low (a : ℕ) (hv : v < 8) (hu : u < 8) :
    (a <<< 64).testBit (8*u+v) = false := by
  rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]

private theorem hi (f : ℕ → ℕ) (v u : ℕ) :
    (broadcast f 8).testBit (key 64 u v) = false := by
  have aux (i : ℕ) (le : 64 ≤ i) : ∀ n ≤ 8, (broadcast f n).testBit i = false := by
    intro n
    induction n with
    | zero => simp [broadcast]
    | succ n ih =>
      intro h
      rw [broadcast,Nat.testBit_or,Nat.testBit_shiftLeft,ih (by omega),
        show 256 = 2^8 from rfl,Nat.testBit_mod_two_pow,
        decide_eq_false (show ¬ i-8*n < 8 by omega)]
      simp
  exact aux _ (by unfold key; omega) 8 le_rfl

private theorem at_high (a u v : ℕ) :
    (a <<< 64).testBit (key 64 u v) = a.testBit (8*u+v) := by
  unfold key
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),
    show 64+8*u+v-64 = 8*u+v by omega,Bool.true_and]

theorem check (ok : supportOK m M E = true) (U : ℕ) : (packed M E U).check m = true := by
  apply List.all_eq_true.mpr
  rintro ⟨b,u,v⟩ h
  obtain ⟨bounds,alt⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ h)
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp bounds
  have u8 : u < 8 := Nat.le_of_ble_eq_true hu
  have v8 : v < 8 := Nat.le_of_ble_eq_true hv
  obtain ⟨r,c⟩ := selectors U u8 v8
  rcases Bool.or_eq_true_iff.mp alt with l|l
  · obtain ⟨z,on⟩ := Bool.and_eq_true_iff.mp l
    have eq : b = 0 := Nat.eq_of_beq_eq_true z
    subst b
    simp only [packed,show key 0 u v = 8*u+v by simp [key],low _ v8 u8,
      Nat.testBit_and,Nat.testBit_xor,r,c,on]
    cases U.testBit u <;> cases U.testBit v <;> decide
  · obtain ⟨z,on⟩ := Bool.and_eq_true_iff.mp l
    have eq : b = 64 := Nat.eq_of_beq_eq_true z
    subst b
    simp only [packed,at_high,Nat.testBit_and,Nat.testBit_xor,hi,r,c,on]
    cases U.testBit u <;> cases U.testBit v <;> rfl

end Board

def recoverBits (M E x y : ℕ) (path : List ℕ) :=
  sub x y && sub y (path.foldl (fun z u => (Board.packed M E u).step z) x)

theorem State.recoverBits (c : State m) {M E x y : ℕ} {path : List ℕ}
    (ok : supportOK m M E = true) (h : Ray.recoverBits M E x y path = true) : c.h x = c.h y := by
  have known (z : ℕ) (p : List ℕ) :
      Knows c.H (c.obs z) (c.obs (p.foldl (fun a u => (Board.packed M E u).step a) z)) := by
    induction p generalizing z with
    | nil => exact congrArg c.H (NCC41.ZeroRecovery.join_self _)
    | cons i p ih =>
      rw [List.foldl_cons]
      exact NCC41.ZeroRecovery.composeRecovery c.run.laws
        (CutMask.sound c (Board.check ok i) z) (ih _)
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  have fwd := NCC41.ZeroRecovery.composeRecovery c.run.laws (known x path) (c.obs_sub hy)
  rw [NCC41.ZeroRecovery.join_comm] at fwd
  exact fwd.symm.trans (c.obs_sub hx)

end PaperTools.Net.Ray
