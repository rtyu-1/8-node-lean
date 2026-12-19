import K33e.Wheel.WheelProfile
import K33e.Wheel.WheelBase

/-! A positive excursion contributes exactly one pullback of the unit
K₂,₃ metric. The complementary arc contains an antipodal tight pair
whenever the removed atom has distance less than two. -/
namespace K33e.Wheel.Profile
noncomputable section
open Classical

variable {X : Grid} {A : Data} {x y : ℝ}

theorem Good.via (h : Good X A) (i j : Bool) {u : ℝ}
    (hx : x ∈ X.pts) (hy : y ∈ X.pts) (hu : u ∈ X.pts)
    (sat : A.p i u + A.p (!i) u = A.m)
    (len : A.arc (i,x) (j,y) + A.arc (i,x) (i,u) + A.arc (j,y) (!i,u) ≤ A.m) :
    A.arc (i,x) (j,y) ≤ A.p i x + A.p j y := by
  have h1 := (abs_le.mp (h.spokes (x := (i,x)) (y := (i,u)) hx hu)).1
  have h2 := (abs_le.mp (h.spokes (x := (j,y)) (y := (!i,u)) hy hu)).1
  dsimp only at h1 h2
  linarith

namespace Excursion
variable (e : Excursion X A)

def phase (x : ℝ) : Fin 3 := if x ≤ e.l then 0 else if x < e.r then 1 else 2

def code (b : Bool) (n : Fin 3) : Nat :=
  if n = 0 then (if b then 2 else 0)
  else if n = 1 then (if b then 5 else 4)
  else if b then 0 else 2

def term : Term (Option Vertex) ℝ :=
  ⟨A.g e.peak, .k23, fun z => match z with
    | none => 6
    | some v => code v.1 (e.phase v.2)⟩

theorem pure : PureTerm none e.term := by
  refine ⟨e.pos, Or.inr ⟨rfl,rfl,?_⟩⟩
  rintro (_ | ⟨i,x⟩) h
  · exact False.elim (h rfl)
  · change code i (e.phase x) ∈ [0,2,4,5]
    exact (show ∀ b n, code b n ∈ [0,2,4,5] by decide +kernel) i (e.phase x)

theorem radial (x : Vertex) :
    e.term.cost * (d e.term.kind (e.term.label (some x)) (e.term.label none) : ℝ) +
      e.peel.rad x = A.rad x := by
  rcases x with ⟨i,x⟩
  have hd : ∀ b n, d .k23 (code b n) 6 = if n = 1 then 2 else 1 := by decide +kernel
  have hh : e.phase x = 1 ↔ e.l < x ∧ x < e.r := by
    unfold phase
    split_ifs <;> simp <;> grind
  simp only [term, Data.rad, peel, hd, hh, drop]
  split <;> norm_num <;> ring

theorem sat_inside (h : Good X A) (hx : x ∈ X.pts) (lo : e.l < x) (hi : x < e.r)
    (i : Bool) : e.peel.p i x + e.peel.p (!i) x = e.peel.m := by
  have hs := h.sat _ hx (e.pos.trans_le (e.floor _ hx lo hi)) i
  simp only [peel]
  linarith

theorem left_side (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (le : x ≤ y) (yl : y ≤ e.l) (i : Bool) :
    e.peel.arc (i,x) (i,y) ≤ e.peel.p i x + e.peel.p i y := by
  have g := e.good h
  have a := g.mono hx hy le
  have b := g.mono hy e.pmem (yl.trans e.before.le)
  rw [Data.arc_symm, add_comm]
  apply g.via i i hy hx e.pmem (e.sat_inside h e.pmem e.before e.after i)
  have hn : i ≠ !i := by cases i <;> decide
  simp only [Data.arc, hn, if_false, if_true, abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonpos (sub_nonpos.mpr b), abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
  linarith

theorem right_side (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (le : x ≤ y) (xr : e.r ≤ x) (i : Bool) :
    e.peel.arc (i,x) (i,y) ≤ e.peel.p i x + e.peel.p i y := by
  have g := e.good h
  have a := g.mono hx hy le
  have b := g.mono e.pmem hx (e.after.le.trans xr)
  apply g.via i i hx hy e.pmem (e.sat_inside h e.pmem e.before e.after i)
  have hn : i ≠ !i := by cases i <;> decide
  simp only [Data.arc, hn, if_false, if_true, abs_of_nonpos (sub_nonpos.mpr a),
    abs_of_nonneg (sub_nonneg.mpr b), abs_of_nonneg (sub_nonneg.mpr (b.trans a))]
  linarith

theorem across (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (xl : x ≤ e.l) (yr : e.r ≤ y) (i : Bool) :
    e.peel.arc (i,x) (!i,y) ≤ e.peel.p i x + e.peel.p (!i) y := by
  have g := e.good h
  have a := g.mono hx e.pmem (xl.trans e.before.le)
  have b := g.mono e.pmem hy (e.after.le.trans yr)
  apply g.via i (!i) hx hy e.pmem (e.sat_inside h e.pmem e.before e.after i)
  have hn : i ≠ !i := by cases i <;> decide
  simp only [Data.arc, hn, if_false, if_true, abs_of_nonpos (sub_nonpos.mpr a),
    abs_of_nonneg (sub_nonneg.mpr b), abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
  linarith

theorem nonneg (h : Good X A) (x : ℝ) (hx : x ∈ X.pts) (i : Bool) : 0 ≤ e.peel.p i x := by
  have hh : e.peel.arc (i,x) (i,x) ≤ e.peel.p i x + e.peel.p i x := by
    rcases le_or_gt x e.l with xl|xl
    · exact e.left_side h hx hx le_rfl xl i
    rcases le_or_gt e.r x with xr|xr
    · exact e.right_side h hx hx le_rfl xr i
    exact (e.good h).saturated (x := (i,x)) (y := (i,x)) hx hx (e.sat_inside h hx xl xr i)
  simp [Data.arc] at hh
  linarith

def delta (i j : Bool) (x y : ℝ) := d .k23 (code i (e.phase x)) (code j (e.phase y))

private theorem phase_mono (le : x ≤ y) : (e.phase x).val ≤ (e.phase y).val := by
  unfold phase
  split_ifs <;> first | exfalso; linarith | decide

private theorem shift_phase (x : ℝ) : e.shift x = (e.phase x).val * A.g e.peak := by
  have h0 : ((0:Fin 3).val : ℝ) = 0 := by norm_num
  have h1 : ((1:Fin 3).val : ℝ) = 1 := by norm_num
  have h2 : ((2:Fin 3).val : ℝ) = 2 := by norm_num
  unfold shift phase
  split_ifs <;> simp only [h0, h1, h2] <;> ring

private theorem delta_eq (le : x ≤ y) (i j : Bool) :
    (e.delta i j x y : ℝ) =
      if i = j then ((e.phase y).val : ℝ) - (e.phase x).val
      else 2 - ((e.phase y).val - ((e.phase x).val : ℝ)) := by
  have h : ∀ (b c : Bool) (u v : Fin 3), u.val ≤ v.val →
      d .k23 (code b u) (code c v) =
      if b = c then v.val-u.val else 2-(v.val-u.val) := by decide +kernel
  have hh := e.phase_mono le
  have hn : (e.phase y).val - (e.phase x).val ≤ 2 := by omega
  rw [delta, h i j _ _ hh]
  split <;> simp only [Nat.cast_sub hn, Nat.cast_sub hh, Nat.cast_ofNat]

theorem arc_identity (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts) (le : x ≤ y)
    (i j : Bool) :
    A.arc (i,x) (j,y) = A.g e.peak * e.delta i j x y + e.peel.arc (i,x) (j,y) := by
  have a := h.mono hx hy le
  have b := (e.good h).mono hx hy le
  simp only [Data.arc, abs_of_nonpos (sub_nonpos.mpr a), abs_of_nonpos (sub_nonpos.mpr b),
    e.delta_eq le]
  simp only [peel, shift_phase]
  split <;> ring

private theorem before_code (xl : x ≤ e.l) : e.phase x = 0 := if_pos xl
private theorem after_code (xr : e.r ≤ x) : e.phase x = 2 := by
  have h := e.before.trans_le (e.after.le.trans xr)
  simp [phase, not_le.mpr h, not_lt.mpr xr]

theorem tight_or_two (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (le : x ≤ y) (i j : Bool) :
    e.peel.arc (i,x) (j,y) ≤ e.peel.p i x + e.peel.p j y ∨ e.delta i j x y = 2 := by
  have eq0 : ∀ (b c : Bool), b ≠ c → d .k23 (code b 0) (code c 0) = 2 := by decide +kernel
  have eq2 : ∀ (b c : Bool), b ≠ c → d .k23 (code b 2) (code c 2) = 2 := by decide +kernel
  have eq02 : ∀ b, d .k23 (code b 0) (code b 2) = 2 := by decide +kernel
  by_cases yl : y ≤ e.l
  · by_cases ij : i = j
    · subst j; exact Or.inl (e.left_side h hx hy le yl i)
    · right
      rw [delta, e.before_code (le.trans yl), e.before_code yl]
      exact eq0 i j ij
  by_cases xr : e.r ≤ x
  · by_cases ij : i = j
    · subst j; exact Or.inl (e.right_side h hx hy le xr i)
    · right
      rw [delta, e.after_code xr, e.after_code (xr.trans le)]
      exact eq2 i j ij
  by_cases xl : x ≤ e.l
  · by_cases yr : e.r ≤ y
    · by_cases ij : i = j
      · subst j
        right
        rw [delta, e.before_code xl, e.after_code yr]
        exact eq02 i
      · have he : j = !i := by cases i <;> cases j <;> simp_all
        subst j
        exact Or.inl (e.across h hx hy xl yr i)
    · left
      rw [Data.arc_symm, add_comm]
      exact (e.good h).saturated (x := (j,y)) (y := (i,x)) hy hx
        (e.sat_inside h hy (lt_of_not_ge yl) (lt_of_not_ge yr) j)
  · left
    exact (e.good h).saturated (x := (i,x)) (y := (j,y)) hx hy
      (e.sat_inside h hx (lt_of_not_ge xl) (lt_of_not_ge xr) i)

theorem ordered_dist (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (le : x ≤ y) (i j : Bool) :
    A.dist (i,x) (j,y) = A.g e.peak * e.delta i j x y + e.peel.dist (i,x) (j,y) := by
  have ha := e.arc_identity h hx hy le i j
  have hp : A.p i x + A.p j y = 2*A.g e.peak + (e.peel.p i x + e.peel.p j y) := by
    simp only [peel]
    ring
  simp only [Data.dist, ha, hp]
  rcases e.tight_or_two h hx hy le i j with h1|h2
  · have hle : ∀ b c u v, d .k23 (code b u) (code c v) ≤ 2 := by decide +kernel
    have hle' : (e.delta i j x y : ℝ) ≤ 2 := by
      have hl : e.delta i j x y ≤ 2 := hle i j _ _
      exact_mod_cast hl
    have hm := mul_le_mul_of_nonneg_left hle' e.pos.le
    rw [min_eq_left h1, min_eq_left (by linarith)]
  · rw [h2, Nat.cast_ofNat, mul_comm (A.g e.peak), min_add_add_left]

theorem dist (h : Good X A) (v w : Vertex) (hv : v.2 ∈ X.pts) (hw : w.2 ∈ X.pts) :
    e.term.cost * (d e.term.kind (e.term.label (some v)) (e.term.label (some w)) : ℝ) +
      e.peel.dist v w = A.dist v w := by
  rcases v with ⟨i,x⟩
  rcases w with ⟨j,y⟩
  change A.g e.peak * e.delta i j x y + _ = _
  rcases le_total x y with le|le
  · exact (e.ordered_dist h hv hw le i j).symm
  · have sym : ∀ b c u v, d .k23 (code b u) (code c v) = d .k23 (code c v) (code b u) :=
      by decide +kernel
    have he : e.delta i j x y = e.delta j i y x := sym i j _ _
    rw [he, e.peel.dist_symm, A.dist_symm]
    exact (e.ordered_dist h hw hv le j i).symm

theorem lift (h : Good X A) (dc : Decomposes X e.peel) : Decomposes X A := by
  obtain ⟨ts,ht,hr,hd⟩ := dc
  refine ⟨e.term :: ts, List.forall_mem_cons.mpr ⟨e.pure,ht⟩,?_,?_⟩
  · intro x hx
    rw [sumDist, blend, distance, hr x hx]
    exact e.radial x
  · intro x hx y hy
    rw [sumDist, blend, distance, hd x hx y hy]
    exact e.dist h x y hx hy

end Excursion

theorem decompose {A : Data} (h : Good X A) (hp : ∀ x ∈ X.pts, ∀ i, 0 ≤ A.p i x) :
    Decomposes X A := by
  by_cases hne : (support X A).Nonempty
  · obtain ⟨e⟩ := excursion h hne
    exact e.lift h (decompose (e.good h) (e.nonneg h))
  · apply base h hp
    intro x hx
    exact le_antisymm (le_of_not_gt (fun hg => hne ⟨x, Finset.mem_filter.mpr ⟨hx,hg⟩⟩))
      (h.gpos _ hx)
termination_by (support X A).card
decreasing_by exact e.smaller

end
end K33e.Wheel.Profile
