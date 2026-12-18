import RayProof

/-! Fast local checks for the eight-site certificates. Each check implies
the original local test; a single support check for each metric suffices.
All masks and arithmetic are ordinary natural numbers. -/

namespace PaperTools.Net.Ray
namespace Quick

/-- Spread the bits of an eight-vertex side set to the row headers.
Each shift doubles the spacing of the groups already separated. -/
def rows (u : Nat) : Nat :=
  let x := Nat.land (Nat.lor u (Nat.shiftLeft u 28)) 0x0000000F0000000F
  let y := Nat.land (Nat.lor x (Nat.shiftLeft x 14)) 0x0003000300030003
  let z := Nat.land (Nat.lor y (Nat.shiftLeft y 7)) 0x0101010101010101
  Nat.mul z 255

def cols (u : Nat) := Nat.mul u 0x0101010101010101

set_option maxHeartbeats 0 in
private theorem broadcast_ok : ∀ u : Fin 256,
    (rows u = Board.broadcast (fun i => if u.val.testBit i then 255 else 0) 8 ∧
     cols u = Board.broadcast (fun _ => u.val) 8) := by decide +kernel

def board (M E u : Nat) : CutMask :=
  let r := rows u
  let c := cols u
  let xy := Nat.xor r c
  let both := Nat.land r c
  ⟨u, Nat.land xy M, Nat.shiftLeft (Nat.land xy E) 64,
        Nat.land both M, Nat.shiftLeft (Nat.land both E) 64⟩

private theorem board_ok {u : Nat} (hu : u < 256) (M E : Nat) :
    board M E u = Board.packed M E u := by
  have h := broadcast_ok ⟨u,hu⟩
  change rows u = _ ∧ cols u = _ at h
  unfold board
  rw [h.1,h.2]
  rfl

def jump (M E x u : Nat) : Nat :=
  bif Nat.ble u 255 then (board M E u).step x else (Board.packed M E u).step x

private theorem jump_ok (M E : Nat) :
    jump M E = fun z u => (Board.packed M E u).step z := by
  funext z u
  unfold jump
  cases h : Nat.ble u 255 with
  | false => rfl
  | true =>
    have hu : u < 256 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h)
    rw [board_ok hu]
    rfl

def line (u : Nat) := Nat.lor (Nat.shiftLeft 255 (Nat.mul 8 u))
                              (Nat.shiftLeft 0x0101010101010101 u)

set_option maxHeartbeats 0 in
private theorem incident : ∀ u v : Fin 8,
    (line u).testBit (8*u.val+v.val) = true ∧
    (line v).testBit (8*u.val+v.val) = true := by decide +kernel

private theorem low (a u v : Nat) (hu : u < 8) (hv : v < 8) :
    (a <<< 64).testBit (8*u+v) = false := by
  rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]

private theorem high (a u v : Nat) :
    (a <<< 64).testBit (key 64 u v) = a.testBit (8*u+v) := by
  unfold key
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),
    show 64+8*u+v-64 = 8*u+v by omega,Bool.true_and]

def records (n : Nat) (xs : List Nat) (q : Nat) : Bool :=
  Nat.beq xs.length n && Nat.beq (Nat.land q 0xffffffffffffffff) 0 &&
    [0,1,2,3,4,5,6,7].all fun u =>
      sub (Nat.land q (Nat.shiftLeft (line u) 64)) (xs.getD u 0)

variable {m : NCC41.Metric} {M E x y kind q : Nat} {xs : List Nat}

private theorem records_ok (support : supportOK m M E = true)
    (h : records m.n xs q = true) : available m xs q = true := by
  obtain ⟨both,on⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨len,lo⟩ := Bool.and_eq_true_iff.mp both
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr (Nat.eq_of_beq_eq_true len),List.all_eq_true.mpr ?_⟩
  rintro ⟨b,u,v⟩ hp
  obtain ⟨bounds,flags⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp support _ hp)
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp bounds
  have u8 : u < 8 := Nat.le_of_ble_eq_true hu
  have v8 : v < 8 := Nat.le_of_ble_eq_true hv
  apply Bool.or_eq_true_iff.mpr
  cases selected : q.testBit (key b u v) with
  | false => exact .inl rfl
  | true =>
    rcases Bool.or_eq_true_iff.mp flags with h₀|h₁
    · have hb : b = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₀).1
      subst b
      have eq : q &&& (2^64-1) = 0 := Nat.eq_of_beq_eq_true lo
      have bad := congrArg (fun t : Nat => t.testBit (key 0 u v)) eq
      have hlt : key 0 u v < 64 := by unfold key; omega
      simp only [Nat.testBit_and,selected,Nat.testBit_two_pow_sub_one,
        decide_eq_true hlt, Bool.and_self, Nat.zero_testBit] at bad
      contradiction
    · have hb : b = 64 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₁).1
      subst b
      have obs (k : Nat) (hk : k < 8) (hit : (line k).testBit (8*u+v) = true) :
          (xs.getD k 0).testBit (key 64 u v) = true := by
        have mem : k ∈ [0,1,2,3,4,5,6,7] := by
          rw [show [0,1,2,3,4,5,6,7] = List.range 8 by decide]; exact List.mem_range.mpr hk
        have eq : (q &&& (line k <<< 64)) &&& xs.getD k 0 = q &&& (line k <<< 64) :=
          beq_iff_eq.mp (List.all_eq_true.mp on k mem)
        have hit' := congrArg (fun t : Nat => t.testBit (key 64 u v)) eq
        simp only [Nat.testBit_and,selected,high,hit,Bool.true_and] at hit'
        exact hit'
      have both := incident ⟨u,u8⟩ ⟨v,v8⟩
      exact .inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
        obs u u8 both.1⟩,obs v v8 both.2⟩)


def row (u : Nat) := Nat.shiftLeft 255 (Nat.mul 8 u)
def col (u : Nat) := Nat.shiftLeft 0x0101010101010101 u

set_option maxHeartbeats 0 in
private theorem star : ∀ u i j : Fin 8,
    ((row u).testBit (8*i.val+j.val) = (i.val == u.val)) ∧
    ((col u).testBit (8*i.val+j.val) = (j.val == u.val)) ∧
    ((row u).testBit (key 64 i j) = false) := by decide +kernel

def balance (m : NCC41.Metric) (M E x y k : Nat) : Bool :=
  if k = 0 then
    Nat.beq x y && Nat.ble x 0xffffffffffffffff
  else if k ≤ 8 then
    let u := k - 1
    Nat.beq x (Nat.shiftLeft (Nat.land (line u) E) 64) &&
      Nat.beq y (Nat.lor (Nat.land (row u) M) (Nat.shiftLeft (Nat.land (col u) E) 64))
  else balanceOK m x y k

private theorem balance_ok (support : supportOK m M E = true)
    (h : balance m M E x y kind = true) : balanceOK m x y kind = true := by
  unfold balance at h
  by_cases z : kind = 0
  · rw [if_pos z] at h
    rw [balanceOK,if_pos z]
    obtain ⟨eq,bound⟩ := Bool.and_eq_true_iff.mp h
    have sm : x < 2^64 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true bound)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr (Nat.eq_of_beq_eq_true eq),List.all_eq_true.mpr ?_⟩
    rintro ⟨i,j⟩ _
    have hx : x.testBit (key 64 i j) = false :=
      Nat.testBit_lt_two_pow (sm.trans_le (Nat.pow_le_pow_right (by decide) (by unfold key; omega)))
    change (!x.testBit (key 64 i j)) = true
    rw [hx]; rfl
  rw [if_neg z] at h
  by_cases small : kind ≤ 8
  · rw [if_pos small] at h
    rw [balanceOK,if_neg z,if_pos small]
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    let u := kind - 1
    have u8 : u < 8 := by unfold u; omega
    have ex : x = (line u &&& E) <<< 64 := Nat.eq_of_beq_eq_true hx
    have ey : y = (row u &&& M) ||| ((col u &&& E) <<< 64) := Nat.eq_of_beq_eq_true hy
    subst x y
    apply List.all_eq_true.mpr
    rintro ⟨b,i,j⟩ hmem
    obtain ⟨bounds,flags⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp support _ hmem)
    obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp bounds
    have i8 : i < 8 := Nat.le_of_ble_eq_true hi
    have j8 : j < 8 := Nat.le_of_ble_eq_true hj
    have r : (row u).testBit (8*i+j) = (i == u) := (star ⟨u,u8⟩ ⟨i,i8⟩ ⟨j,j8⟩).1
    have c : (col u).testBit (8*i+j) = (j == u) := (star ⟨u,u8⟩ ⟨i,i8⟩ ⟨j,j8⟩).2.1
    have r0 : (row u).testBit (key 64 i j) = false := (star ⟨u,u8⟩ ⟨i,i8⟩ ⟨j,j8⟩).2.2
    rcases Bool.or_eq_true_iff.mp flags with h₀|h₁
    · have hb : b = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₀).1
      have set : M.testBit (8*i+j) = true := (Bool.and_eq_true_iff.mp h₀).2
      subst b
      simp only [show key 0 i j = 8*i+j by simp [key], Nat.testBit_or,
        low _ _ _ i8 j8, Nat.testBit_and,r,set,Bool.and_true,Bool.or_false]
      simp [u]
    · have hb : b = 64 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₁).1
      have set : E.testBit (8*i+j) = true := (Bool.and_eq_true_iff.mp h₁).2
      subst b
      have both : line u = row u ||| col u := rfl
      simp only [if_neg (show (64 : Nat) ≠ 0 by decide),both,high,Nat.testBit_or,
        Nat.testBit_and,r0,r,c,set,Bool.and_true,Bool.false_and,Bool.false_or]
      simp [u]
  · rw [if_neg small] at h
    exact h

end Quick

def Fact.quickAccept (m : NCC41.Metric) (M E : Nat) : Fact → Bool
  | .cmi .. => true
  | .recs xs q js => Quick.records m.n xs q && bitsOK q js
  | .eq x y path _ => sub x y && sub y (path.foldl (Quick.jump M E) x)
  | .bal x y k js _ => Quick.balance m M E x y k && bitsOK y js

theorem Fact.accept_of_quick {m : NCC41.Metric} {M E : Nat} {f : Fact}
    (support : supportOK m M E = true) (ok : f.quickAccept m M E = true) :
    f.accept m M E = true := by
  cases f with
  | cmi => rfl
  | recs xs q js =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨Quick.records_ok support a,b⟩
  | eq x y path r =>
    rw [Fact.quickAccept,Quick.jump_ok] at ok
    exact ok
  | bal x y k js r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨Quick.balance_ok support a,b⟩

#print axioms Fact.accept_of_quick
end PaperTools.Net.Ray
