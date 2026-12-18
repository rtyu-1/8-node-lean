import Gamma.Automorphism
import Gamma.Units

/-! A mask has two 16 × 16 layers, one for the source messages and
one for transmissions. Apply a permutation to whole columns, then to
whole rows of the two layers in parallel. -/

namespace PaperTools.Net.Gamma

namespace Grid

def rows : ℕ := (2^16-1) ||| ((2^16-1) <<< 256)

def column : ℕ → ℕ
  | 0 => 0
  | n+1 => column n ||| 2^(16*n)

def gather (p : Array ℕ) (k mask y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    gather p k mask y n ||| (((y >>> (k * p.getD n n)) &&& mask) <<< (k*n))

def pull (p : Array ℕ) (y : ℕ) : ℕ :=
  gather p 16 rows (gather p 1 (column 32) y 16) 16

private theorem column_bit (n j : ℕ) :
    (column n).testBit j = true ↔ ∃ i, i < n ∧ j = 16*i := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    rw [column,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨i,h,e⟩ | e)
      · exact ⟨i,Nat.lt_succ_of_lt h,e⟩
      · exact ⟨n,Nat.lt_succ_self _,e.symm⟩
    · rintro ⟨i,h,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact .inl ⟨i,h,e⟩
      · subst i; exact .inr e.symm

private theorem rows_bit (j : ℕ) :
    rows.testBit j = true ↔ j < 16 ∨ 256 ≤ j ∧ j < 272 := by
  rw [rows,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one,Bool.or_eq_true,Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  omega

private theorem gather_bit (p : Array ℕ) (y k mask j u : ℕ)
    (support : ∀ i < 16, k*i ≤ j → (mask.testBit (j-k*i) = true ↔ i = u))
    (lo : k*u ≤ j) (n : ℕ) (hn : n ≤ 16) :
    (gather p k mask y n).testBit j = (decide (u < n) && y.testBit (k*p.getD u u + (j-k*u))) := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather,Nat.testBit_or,ih (by omega),Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_shiftRight]
    by_cases e : n = u
    · subst n
      rw [decide_eq_true lo, (support u hn lo).mpr rfl]
      simp
    · have eq : (u < n+1) = (u < n) := propext (by omega)
      by_cases h : k*n ≤ j
      · have off := Bool.eq_false_iff.mpr (mt (support n hn h).mp e)
        simp [off,eq]
      · simp [h,eq]

private theorem row_bit (p : Array ℕ) (y b u v : ℕ)
    (hb : b = 0 ∨ b = 256) (hu : u < 16) (hv : v < 16) :
    (gather p 16 rows y 16).testBit (key b u v) =
    y.testBit (key b (p.getD u u) v) := by
  unfold key
  have support : ∀ i < 16, 16*i ≤ b+16*u+v →
      (rows.testBit (b+16*u+v-16*i) = true ↔ i = u) := by
    intro i hi le
    rw [rows_bit]
    omega
  rw [gather_bit p y 16 rows _ u support (by omega) 16 le_rfl,decide_eq_true hu,Bool.true_and]
  congr 1
  omega

private theorem col_bit (p : Array ℕ) (y b u v : ℕ)
    (hb : b = 0 ∨ b = 256) (hu : u < 16) (hv : v < 16) :
    (gather p 1 (column 32) y 16).testBit (key b u v) =
    y.testBit (key b u (p.getD v v)) := by
  unfold key
  have support : ∀ i < 16, 1*i ≤ b+16*u+v →
      ((column 32).testBit (b+16*u+v-1*i) = true ↔ i = v) := by
    intro i hi le
    rw [column_bit]
    constructor
    · rintro ⟨t,_,e⟩
      omega
    · intro e
      rcases hb with hb|hb
      · exact ⟨u,by omega,by omega⟩
      · exact ⟨16+u,by omega,by omega⟩
  rw [gather_bit p y 1 (column 32) _ v support (by omega) 16 le_rfl,
    decide_eq_true hv,Bool.true_and]
  congr 1
  omega

theorem pull_bit (p : Array ℕ) (y b u v : ℕ)
    (hb : b = 0 ∨ b = 256) (hu : u < 16) (hv : v < 16) (hi : p.getD u u < 16) :
    (pull p y).testBit (key b u v) = y.testBit (key b (p.getD u u) (p.getD v v)) := by
  rw [pull,row_bit p _ _ _ _ hb hu hv,col_bit p _ _ _ _ hb hi hv]

end Grid

def carriesFast (p : Array ℕ) (x y : ℕ) : Bool := Nat.beq x (Grid.pull p y)

theorem carries_of_fast {m : NCC41.Metric} (c : State m) (size : m.n ≤ 16)
    {p : Array ℕ} {x y : ℕ} (ok : autoOK m p = true) (fast : carriesFast p x y = true) :
    carries m p x y = true := by
  apply List.all_eq_true.mpr
  rintro ⟨b,u,v⟩ mem
  obtain ⟨hb,hu,hv⟩ := c.bounds mem
  have pos := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have row := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pos u (List.mem_range.mpr hu))).1
  have hi := Nat.lt_of_succ_le (Nat.ble_eq.mp row)
  have eq : x = Grid.pull p y := Nat.beq_eq.mp fast
  exact beq_iff_eq.mpr (eq.symm ▸ Grid.pull_bit p y b u v hb
    (lt_of_lt_of_le hu size) (lt_of_lt_of_le hv size) (lt_of_lt_of_le hi size))

end PaperTools.Net.Gamma
