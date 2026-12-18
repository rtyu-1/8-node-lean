import RayCatalog

/-!
A column is addressed by a digit position in a big integer. The address
map is a witness: every lookup is checked against the actual column.
The radix exceeds the sum of all unsigned contributions, hence digits
cannot interfere. The proof works for an arbitrary table, even one with
duplicate keys, and does not rely on a probabilistic fingerprint.
-/
namespace PaperTools.Net.Ray.Packed

def keyAt (table i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight table (Nat.mul 130 i)) 1361129467683753853853498429727072845823

def slot (bits i k : ℕ) := Nat.shiftLeft k (Nat.mul bits i)

structure Digest where
  ok : Bool
  pos : ℕ
  neg : ℕ
  total : ℕ

def zero : Digest := ⟨true,0,0,0⟩
def fail : Digest := ⟨false,0,0,0⟩
def plus (x y : Digest) : Digest :=
  ⟨x.ok && y.ok, Nat.add x.pos y.pos, Nat.add x.neg y.neg, Nat.add x.total y.total⟩

def single (table bits i key p n : ℕ) : Digest :=
  ⟨Nat.beq (keyAt table i) key, slot bits i p, slot bits i n, Nat.add p n⟩

def digit (b x j : ℕ) : ℕ := x / b^j % b

private theorem add_digit {b x y : ℕ} (h : ∀ i, digit b x i + digit b y i < b) (j : ℕ) :
    digit b (x+y) j = digit b x j + digit b y j := by
  have q (i : ℕ) : (x+y) / b^i = x / b^i + y / b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
      exact Nat.add_div_eq_of_add_mod_lt (h i)
  unfold digit
  rw [q,Nat.add_mod]
  exact Nat.mod_eq_of_lt (h j)

private theorem slot_digit {k i bits : ℕ} (lt : k < 2^bits) (j : ℕ) :
    digit (2^bits) (slot bits i k) j = if j = i then k else 0 := by
  have pos : 0 < 2^bits := Nat.zero_lt_of_lt lt
  have e : slot bits i k = k*(2^bits)^i := by
    change k <<< (bits*i) = _
    rw [Nat.shiftLeft_eq,pow_mul]
  unfold digit
  rw [e]
  rcases lt_trichotomy j i with h|h|h
  · rw [if_neg h.ne]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hd,pow_add,pow_succ]
    have ee : k * ((2^bits)^j * 2^bits * (2^bits)^d) =
        (k * (2^bits)^d * (2^bits)) * (2^bits)^j := by ring
    rw [ee,Nat.mul_div_cancel _ (pow_pos pos _),Nat.mul_mod_left]
  · rw [h,if_pos rfl,Nat.mul_div_cancel _ (pow_pos pos _),Nat.mod_eq_of_lt lt]
  · rw [if_neg (Ne.symm h.ne)]
    have small : k * (2^bits)^i < (2^bits)^j := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right pos (Nat.succ_le_of_lt h))
      rw [pow_succ,Nat.mul_comm k]
      exact Nat.mul_lt_mul_of_pos_left lt (pow_pos pos _)
    rw [Nat.div_eq_of_lt small,Nat.zero_mod]

noncomputable section
variable {table bits : ℕ} {f : ℕ → ℝ}

def value (table bits limit : ℕ) (f : ℕ → ℝ) (x : Digest) :=
  ∑ j ∈ Finset.range limit, ((digit (2^bits) x.pos j : ℝ) - digit (2^bits) x.neg j) *
    f (keyAt table j)

structure Exact (table bits : ℕ) (f : ℕ → ℝ) (x : Digest) (v : ℝ) : Prop where
  bounded : ∀ j, digit (2^bits) x.pos j + digit (2^bits) x.neg j ≤ x.total
  repr : ∃ limit : ℕ, ∀ t ≥ limit, value table bits t f x = v

theorem zero_exact : Exact table bits f zero 0 := by
  constructor
  · simp [zero,digit]
  · exact ⟨0,by simp [value,zero,digit]⟩

theorem single_exact {i c p n : ℕ} (ok : (single table bits i c p n).ok = true)
    (bound : (single table bits i c p n).total < 2^bits) :
    Exact table bits f (single table bits i c p n) (((p : ℝ) - n) * f c) := by
  have key : keyAt table i = c := Nat.eq_of_beq_eq_true ok
  change p+n < _ at bound
  have pos : p < 2^bits := by omega
  have neg : n < 2^bits := by omega
  constructor
  · intro j
    change digit _ (slot bits i p) j + digit _ (slot bits i n) j ≤ p+n
    rw [slot_digit pos,slot_digit neg]
    split <;> omega
  · refine ⟨i+1,?_⟩
    intro t ht
    have mem : i ∈ Finset.range t := Finset.mem_range.mpr ht
    rw [value,Finset.sum_eq_single_of_mem i mem]
    · simp [single,slot_digit pos,slot_digit neg,key]
    · intro j _ ne
      simp [single,slot_digit pos,slot_digit neg,ne]

theorem plus_exact {a b : Digest} {x y : ℝ} (ha : Exact table bits f a x)
    (hb : Exact table bits f b y) (bound : (plus a b).total < 2^bits) :
    Exact table bits f (plus a b) (x+y) := by
  change a.total + b.total < _ at bound
  have left (i : ℕ) : digit (2^bits) (a.pos+b.pos) i =
      digit (2^bits) a.pos i + digit (2^bits) b.pos i := by
    apply add_digit
    intro j
    have := ha.bounded j
    have := hb.bounded j
    omega
  have right (i : ℕ) : digit (2^bits) (a.neg+b.neg) i =
      digit (2^bits) a.neg i + digit (2^bits) b.neg i := by
    apply add_digit
    intro j
    have := ha.bounded j
    have := hb.bounded j
    omega
  constructor
  · intro j
    change digit _ (a.pos+b.pos) j + digit _ (a.neg+b.neg) j ≤ a.total+b.total
    rw [left,right]
    have := ha.bounded j
    have := hb.bounded j
    omega
  · obtain ⟨l,hl⟩ := ha.repr
    obtain ⟨m,hm⟩ := hb.repr
    refine ⟨max l m,?_⟩
    intro t ht
    rw [← hl t (le_trans (le_max_left _ _) ht),← hm t (le_trans (le_max_right _ _) ht)]
    unfold value
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((digit _ (a.pos+b.pos) i : ℝ) - digit _ (a.neg+b.neg) i) * _ = _
    rw [left,right,Nat.cast_add,Nat.cast_add]
    ring

end

def encode (table bits p n : ℕ) : Row → List ℕ → Digest
  | [], [] => zero
  | (i, .ofNat k) :: xs, j :: js =>
      plus (single table bits j i (Nat.mul p k) (Nat.mul n k)) (encode table bits p n xs js)
  | (i, .negSucc k) :: xs, j :: js =>
      plus (single table bits j i (Nat.mul n (Nat.succ k)) (Nat.mul p (Nat.succ k)))
        (encode table bits p n xs js)
  | _, _ => fail

inductive Block where
  | leaf (k : ℕ) (f : Fact) (js : List ℕ)
  | node (l r : Block)

def aggregate (m : NCC41.Metric) (M E table bits : ℕ) : Block → Digest
  | .leaf k f js => bif f.accept m M E then encode table bits k 0 f.row js else fail
  | .node l r => plus (aggregate m M E table bits l) (aggregate m M E table bits r)

def cancels (bits : ℕ) (a : Digest) : Bool :=
  a.ok && Nat.ble a.total ((1 <<< bits) - 1) && Nat.beq a.pos a.neg

def verify (m : NCC41.Metric) (M E d table bits : ℕ) (t : Block) (js : List ℕ) : Bool :=
  supportOK m M E && Nat.ble 1 d &&
  cancels bits (plus (aggregate m M E table bits t) (encode table bits 0 d (target m) js))

noncomputable section
variable {table bits p n : ℕ} {f : ℕ → ℝ}

private theorem split_total {a b : Digest} {k : ℕ} (bound : (plus a b).total < k) :
    a.total < k ∧ b.total < k := by
  change a.total + b.total < k at bound
  omega

theorem encode_exact {r : Row} {js : List ℕ}
    (ok : (encode table bits p n r js).ok = true)
    (bound : (encode table bits p n r js).total < 2^bits) :
    Exact table bits f (encode table bits p n r js) (((p : ℝ) - n) * eval f r) := by
  induction r generalizing js with
  | nil =>
    cases js with
    | nil => simpa [encode] using (zero_exact (table := table) (bits := bits) (f := f))
    | cons => contradiction
  | cons a r ih =>
    obtain ⟨i,k⟩ := a
    cases js with
    | nil => cases k <;> contradiction
    | cons j js =>
      cases k with
      | ofNat k =>
        rw [encode] at ok bound ⊢
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨b₁,b₂⟩ := split_total bound
        have e := plus_exact (single_exact (f := f) h₁ b₁) (ih h₂ b₂) bound
        change Exact table bits f _ ((((p*k : ℕ) : ℝ) - (n*k : ℕ)) * f i + _) at e
        rw [eval_cons]
        convert e using 1
        simp only [Nat.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast]
        ring
      | negSucc k =>
        rw [encode] at ok bound ⊢
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨b₁,b₂⟩ := split_total bound
        have e := plus_exact (single_exact (f := f) h₁ b₁) (ih h₂ b₂) bound
        change Exact table bits f _ ((((n*(k+1) : ℕ) : ℝ) - (p*(k+1) : ℕ)) * f i + _) at e
        rw [eval_cons]
        convert e using 1
        simp only [Nat.cast_mul,Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
        ring

variable {m : NCC41.Metric} {M E : ℕ}

theorem aggregation (c : State m) (support : supportOK m M E = true) (t : Block)
    (ok : (aggregate m M E table bits t).ok = true)
    (bound : (aggregate m M E table bits t).total < 2^bits) :
    ∃ v : ℝ, 0 ≤ v ∧ Exact table bits c.value (aggregate m M E table bits t) v := by
  induction t with
  | leaf k fact js =>
    rw [aggregate] at ok bound ⊢
    cases acc : fact.accept m M E with
    | false => rw [acc] at ok; contradiction
    | true =>
      rw [acc] at ok bound
      have positive := c.local_rule support fact acc
      exact ⟨_,mul_nonneg (by simp) positive,encode_exact (r := fact.row)
        (p := k) (n := 0) (js := js) ok bound⟩
  | node l r il ir =>
    rw [aggregate] at ok bound ⊢
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b₁,b₂⟩ := split_total bound
    obtain ⟨x,hx,ex⟩ := il h₁ b₁
    obtain ⟨y,hy,ey⟩ := ir h₂ b₂
    exact ⟨x+y,add_nonneg hx hy,plus_exact ex ey bound⟩

theorem cancel_exact {a : Digest} {v : ℝ} (h : cancels bits a = true)
    (repr : Exact table bits f a v) : v = 0 := by
  obtain ⟨t,ht⟩ := repr.repr
  have eq := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [← ht t le_rfl]
  simp [value,eq]

theorem normal {d : ℕ} {t : Block} {js : List ℕ}
    (valid : m.Valid) (size : m.n ≤ 8) (ok : verify m M E d table bits t js = true) :
    NormalBound m := by
  intro H s p run fresh hs hp
  let c : State m := ⟨H,s,p,run,fresh,hs,hp,valid⟩
  obtain ⟨h,cancel⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨support,hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨good,lt⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cancel).1
  have bound := Nat.le_of_ble_eq_true lt
  rw [Nat.shiftLeft_eq,one_mul] at bound
  have strict := Nat.lt_of_le_pred (Nat.two_pow_pos bits) bound
  obtain ⟨b₁,b₂⟩ := split_total strict
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨v,hv,e⟩ := aggregation c support t h₁ b₁
  have eq := cancel_exact cancel (plus_exact e (encode_exact h₂ b₂) strict)
  rw [Nat.cast_zero,zero_sub,neg_mul,← sub_eq_add_neg] at eq
  have pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.le_of_ble_eq_true hd)
  have lower : 0 ≤ eval c.value (target m) := by
    apply nonneg_of_mul_nonneg_right _ pos
    rw [← sub_eq_zero.mp eq]
    exact hv
  apply sub_nonneg.mp
  rw [c.gap size]
  simpa only [eval,target,List.map_map,Function.comp_def, State.bit_col] using lower

end
end PaperTools.Net.Ray.Packed
