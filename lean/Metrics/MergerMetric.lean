import Metrics.MergerPair

/-!
# Equal outside distances

Use half the distance between the twins as the crossing price in the
three-vertex quotient. The triangle inequality bounds it by every
crossing price, including in a pseudometric with zero distances.
-/
noncomputable section
namespace PaperTools.Merger

structure Twins (S : Finset ℕ) (d : ℕ → ℕ → ℝ) where
  u : ℕ
  w : ℕ
  met : Semi S d
  hu : u ∈ S
  hw : w ∈ S
  dif : u ≠ w
  eq : ∀ x ∈ S, x ≠ u → x ≠ w → d u x = d w x
  many : 4 ≤ S.card

namespace Twins
variable {S : Finset ℕ} {d : ℕ → ℕ → ℝ} (t : Twins S d)

def h : ℝ := d t.u t.w / 2

def side (x : ℕ) := decide (x = t.u ∨ x = t.w)

def code (x : ℕ) := if x = t.u then 0 else if x = t.w then 2 else 1

def rep (x : ℕ) := if x = t.w then t.u else x

def pos (i : ℕ) : ℝ := (i : ℝ) * t.h

def three : Quotient S where
  f := t.code
  sites := Finset.range 3
  m := fun x y => |t.pos x - t.pos y|
  metric := {
    nonneg := fun _ _ _ _ => abs_nonneg _
    diag := by intros; simp
    symm := fun _ _ _ _ => abs_sub_comm _ _
    triangle := fun _ _ _ _ _ _ => abs_sub_le _ _ _ }
  into := by
    intro x _
    rw [Finset.mem_range,code]
    split
    · decide
    split <;> decide
  fewer := by
    rw [Finset.card_range]
    have := t.many
    omega

def rest : Quotient S where
  f := t.rep
  sites := S.erase t.w
  m := d
  metric := {
    nonneg := fun x hx y hy => t.met.nonneg x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy)
    diag := fun x hx => t.met.diag x (Finset.mem_of_mem_erase hx)
    symm := fun x hx y hy => t.met.symm x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy)
    triangle := fun x hx y hy z hz => t.met.triangle x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) }
  into := by
    intro x hx
    rw [Finset.mem_erase,rep]
    split
    · exact ⟨t.dif,t.hu⟩
    · exact ⟨by assumption,hx⟩
  fewer := (Finset.card_erase_of_mem t.hw).le

theorem nonneg : 0 ≤ t.h := div_nonneg (t.met.nonneg _ t.hu _ t.hw) (by norm_num)

theorem a_left : t.three.Collapses t.side false 1 := by
  intro x
  change t.code x = 1 ↔ _
  by_cases hu : x = t.u <;> by_cases hw : x = t.w <;> simp [code,side,hu,hw,t.dif,t.dif.symm]

theorem b_right : t.rest.Collapses t.side true t.u := by
  intro x
  change t.rep x = t.u ↔ _
  by_cases hw : x = t.w <;> simp [rep,side,hw]

theorem outside {x : ℕ} (hx : t.side x = false) : x ≠ t.u ∧ x ≠ t.w := by
  simpa [side] using hx

theorem inside {x : ℕ} (hx : t.side x = true) : x = t.u ∨ x = t.w :=
  of_decide_eq_true hx

theorem across {x y : ℕ} (hy : y ∈ S) (ix : t.side x = true) (oy : t.side y = false) :
    t.three.value x y = t.h ∧ t.rest.value x y = d x y ∧ t.h ≤ d x y := by
  obtain ⟨yu,yw⟩ := t.outside oy
  have eq := t.eq y hy yu yw
  have low : t.h ≤ d t.u y := by
    unfold h
    linarith only [t.met.triangle _ t.hu _ t.hw _ hy,t.met.symm _ hy _ t.hw,eq]
  have a : t.three.value x y = t.h := by
    change |t.pos (t.code x) - t.pos (t.code y)| = _
    rw [show t.code y = 1 from (t.a_left y).mpr oy]
    rcases t.inside ix with rfl | rfl
    · simp [code,pos,abs_of_nonneg t.nonneg]
    · have hb : t.code t.w = 2 := by simp [code,t.dif.symm]
      rw [hb,pos,pos,Nat.cast_ofNat,Nat.cast_one,one_mul,
        show 2 * t.h - t.h = t.h by ring,abs_of_nonneg t.nonneg]
  refine ⟨a,?_⟩
  change d (t.rep x) (t.rep y) = d x y ∧ _
  rw [show t.rep x = t.u from (t.b_right x).mpr ix,rep,if_neg yw]
  rcases t.inside ix with rfl | rfl
  · exact ⟨rfl,low⟩
  · exact ⟨eq,low.trans_eq eq⟩

theorem symmetric (q : Quotient S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    q.value x y = q.value y x :=
  q.metric.symm _ (q.into x hx) _ (q.into y hy)

theorem crossing {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (ne : t.side x ≠ t.side y) :
    t.three.value x y = t.h ∧ t.rest.value x y = d x y ∧ t.h ≤ d x y := by
  cases ix : t.side x with
  | true => exact t.across hy ix (by simpa [ix] using ne)
  | false =>
    rw [symmetric t.three hx hy, symmetric t.rest hx hy,t.met.symm _ hx _ hy]
    exact t.across hx (by simpa [ix] using ne) ix

theorem within {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (e : t.side x = t.side y) :
    t.three.value x y + t.rest.value x y = d x y := by
  cases ix : t.side x with
  | false =>
    have iy := e.symm.trans ix
    rw [t.three.zero hx (((t.a_left x).mpr ix).trans ((t.a_left y).mpr iy).symm),zero_add]
    change d (t.rep x) (t.rep y) = _
    rw [rep,rep,if_neg (t.outside ix).2,if_neg (t.outside iy).2]
  | true =>
    have iy := e.symm.trans ix
    rw [t.rest.zero hx (((t.b_right x).mpr ix).trans ((t.b_right y).mpr iy).symm),add_zero]
    have uw : t.three.value t.u t.w = d t.u t.w := by
      change |t.pos (t.code t.u) - t.pos (t.code t.w)| = _
      have scale : 2 * t.h = d t.u t.w := by unfold h; ring
      simp [code,t.dif.symm,pos,scale,abs_of_nonneg (t.met.nonneg _ t.hu _ t.hw)]
    rcases t.inside ix with rfl | rfl <;> rcases t.inside iy with rfl | rfl
    · rw [t.three.zero t.hu rfl,t.met.diag _ t.hu]
    · exact uw
    · rw [symmetric t.three t.hw t.hu,uw,t.met.symm _ t.hu _ t.hw]
    · rw [t.three.zero t.hw rfl,t.met.diag _ t.hw]

def couple : Couple S d where
  a := t.three
  b := t.rest
  side := t.side
  h := t.h
  nonneg := t.nonneg
  rootA := 1
  rootB := t.u
  left := t.a_left
  right := t.b_right
  split := by
    intro x hx y hy ne
    obtain ⟨a,b,c⟩ := t.crossing hx hy ne
    exact ⟨a.ge,c.trans_eq b.symm⟩
  budget := by
    intro x hx y hy
    by_cases he : t.side x = t.side y
    · simpa [he] using t.within hx hy he
    · obtain ⟨a,b,_⟩ := t.crossing hx hy he
      rw [if_pos (bne_iff_ne.mpr he),a,b,add_comm]

end Twins
end PaperTools.Merger
