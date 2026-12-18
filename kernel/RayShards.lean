import RayPacked

/-!
Each large witness is checked in independent kernel invocations. A shard
exports its exact sums and the bound on their digits. The final theorem
only references those proved sums; the selected table and radix agree
definitionally at every composition step.
-/
namespace PaperTools.Net.Ray.Packed

def Part (m : NCC41.Metric) (M E table bits : ℕ) (a : Digest) : Prop :=
  ∀ c : State m, supportOK m M E = true → a.total < 2^bits →
    ∃ v : ℝ, 0 ≤ v ∧ Exact table bits c.value a v

theorem leafPart (m : NCC41.Metric) (M E table bits : ℕ) (a : Digest)
    (t : Block) (eq : aggregate m M E table bits t = a) (ok : a.ok = true) :
    Part m M E table bits a := by
  subst a
  intro c supp bound
  exact aggregation c supp t ok bound

theorem joinPart (m : NCC41.Metric) (M E table bits : ℕ) (a b : Digest)
    (ha : Part m M E table bits a) (hb : Part m M E table bits b) :
    Part m M E table bits (plus a b) := by
  intro c supp bound
  have ha' : a.total < 2^bits := lt_of_le_of_lt (Nat.le_add_right _ _) bound
  have hb' : b.total < 2^bits := lt_of_le_of_lt (Nat.le_add_left _ _) bound
  obtain ⟨x,hx,ex⟩ := ha c supp ha'
  obtain ⟨y,hy,ey⟩ := hb c supp hb'
  exact ⟨x+y,add_nonneg hx hy,plus_exact ex ey bound⟩

def closeCheck (m : NCC41.Metric) (M E d table bits : ℕ) (a : Digest) (js : List ℕ) : Bool :=
  supportOK m M E && Nat.ble 1 d &&
  cancels bits (plus a (encode table bits 0 d (target m) js))

theorem finish {m : NCC41.Metric} {M E d table bits : ℕ} {a : Digest} {js : List ℕ}
    (valid : m.Valid) (size : m.n ≤ 8) (h : Part m M E table bits a)
    (ok : closeCheck m M E d table bits a js = true) : NormalBound m := by
  intro H s p run fresh hs hp
  let c : State m := ⟨H,s,p,run,fresh,hs,hp,valid⟩
  obtain ⟨h',cancel⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨support,hd⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨good,lt⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cancel).1
  have bound := Nat.le_of_ble_eq_true lt
  rw [Nat.shiftLeft_eq,one_mul] at bound
  have strict := Nat.lt_of_le_pred (Nat.two_pow_pos bits) bound
  have b₁ : a.total < 2^bits := lt_of_le_of_lt (Nat.le_add_right _ _) strict
  have b₂ : (encode table bits 0 d (target m) js).total < 2^bits :=
    lt_of_le_of_lt (Nat.le_add_left _ _) strict
  obtain ⟨v,hv,e⟩ := h c support b₁
  have eq := cancel_exact cancel (plus_exact e
    (encode_exact (Bool.and_eq_true_iff.mp good).2 b₂) strict)
  rw [Nat.cast_zero,zero_sub,neg_mul,← sub_eq_add_neg] at eq
  have pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.le_of_ble_eq_true hd)
  have lower : 0 ≤ eval c.value (target m) := by
    apply nonneg_of_mul_nonneg_right _ pos
    rw [← sub_eq_zero.mp eq]
    exact hv
  apply sub_nonneg.mp
  rw [c.gap size]
  simpa only [eval,target,List.map_map,Function.comp_def, State.bit_col] using lower

end PaperTools.Net.Ray.Packed
