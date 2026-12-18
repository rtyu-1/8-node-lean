import RayPacked
import RayLocal

namespace PaperTools.Net.Ray.Packed.Rapid

def compact (table bits k : ℕ) : Fact → List ℕ → Digest
  | .cmi x y z, [a,b,c,d] =>
    let check := Nat.beq (keyAt table a) (Nat.mul 2 (Nat.lor x z)) &&
      Nat.beq (keyAt table b) (Nat.mul 2 (Nat.lor y z)) &&
      Nat.beq (keyAt table c) (Nat.mul 2 z) &&
      Nat.beq (keyAt table d) (Nat.mul 2 (Nat.lor (Nat.lor x y) z))
    ⟨check, Nat.add (slot bits a k) (slot bits b k), Nat.add (slot bits c k) (slot bits d k),
      Nat.mul k 4⟩
  | .eq x y _ rev, [a,b] =>
    let check := Nat.beq (keyAt table a) (Nat.mul 2 x) && Nat.beq (keyAt table b) (Nat.mul 2 y)
    let pa := slot bits a k
    let pb := slot bits b k
    ⟨check, bif rev then pb else pa, bif rev then pa else pb, Nat.mul k 2⟩
  | f, js => encode table bits k 0 f.row js

private theorem compact_eq (table bits k : ℕ) (f : Fact) (js : List ℕ) :
    compact table bits k f js = encode table bits k 0 f.row js := by
  have slot_zero (i : ℕ) : slot bits i 0 = 0 := by
    change (0 : ℕ) <<< (bits*i) = 0
    rw [Nat.shiftLeft_eq, zero_mul]
  have positive (a : ℕ) (j : ℕ) (r : Row) (l : List ℕ) :
      encode table bits k 0 ((a,1) :: r) (j :: l) =
        plus (single table bits j a k 0) (encode table bits k 0 r l) := by
    change plus (single table bits j a (k*1) (0*1)) _ = _
    rw [mul_one]
  have negative (a : ℕ) (j : ℕ) (r : Row) (l : List ℕ) :
      encode table bits k 0 ((a,-1) :: r) (j :: l) =
        plus (single table bits j a 0 k) (encode table bits k 0 r l) := by
    change plus (single table bits j a (0*1) (k*1)) _ = _
    rw [mul_one,mul_one]
  have nl (a b : ℕ) : Nat.lor a b = a ||| b := rfl
  cases f with
  | cmi x y z =>
    match js with
    | a::b::c::d::[] =>
      simp only [compact, Fact.row,positive,negative,encode.eq_1]
      simp [eCol,plus,single,zero,slot_zero,Bool.and_assoc,nl]
      ring
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl
  | eq x y jp rev =>
    match js with
    | a::b::[] =>
      cases rev <;> simp [compact, Fact.row, sign, opposite, positive, negative,
        encode.eq_1, eCol, plus, single, zero, slot_zero]
      <;> ring
    | [] | [_] | _::_::_::_ => rfl
  | recs | bal => rfl

def aggregateFast (m : NCC41.Metric) (M E table bits : ℕ) : Block → Digest
  | .leaf k f js => bif f.quickAccept m M E then compact table bits k f js else fail
  | .node l r => plus (aggregateFast m M E table bits l) (aggregateFast m M E table bits r)

theorem aggregate_eq {m : NCC41.Metric} {M E table bits : ℕ} {t : Block}
    (support : supportOK m M E = true)
    (ok : (aggregateFast m M E table bits t).ok = true) :
    aggregateFast m M E table bits t = aggregate m M E table bits t := by
  induction t with
  | leaf k f js =>
    rw [aggregateFast] at ok ⊢
    cases acc : f.quickAccept m M E with
    | false => rw [acc] at ok; contradiction
    | true =>
      rw [aggregate,Fact.accept_of_quick support acc,compact_eq]
  | node l r il ir =>
    rw [aggregateFast] at ok ⊢
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    rw [aggregate,il hl,ir hr]

def test (m : NCC41.Metric) (M E d table bits : ℕ) (t : Block) (js : List ℕ) : Bool :=
  supportOK m M E && Nat.ble 1 d &&
  cancels bits (plus (aggregateFast m M E table bits t) (encode table bits 0 d (target m) js))

theorem test_sound {m : NCC41.Metric} {M E d table bits : ℕ} {t : Block} {js : List ℕ}
    (ok : test m M E d table bits t js = true) : verify m M E d table bits t js = true := by
  unfold test at ok
  have both := Bool.and_eq_true_iff.mp ok
  have support := (Bool.and_eq_true_iff.mp both.1).1
  have terms := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both.2).1).1
  have good : (aggregateFast m M E table bits t).ok = true := (Bool.and_eq_true_iff.mp terms).1
  rw [aggregate_eq support good] at ok
  exact ok

#print axioms test_sound
end PaperTools.Net.Ray.Packed.Rapid
