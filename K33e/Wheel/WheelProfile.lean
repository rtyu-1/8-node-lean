import K33e.Wheel.WheelPure
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Peeling an antipodal pair of high arcs

On one half of a circle keep a pair of spoke lengths p₀,p₁ and an
excess g shared by opposite points. The represented spoke lengths are
pᵢ+g. At a point with positive excess the two pᵢ add to the half-perimeter.
The stronger Lipschitz bound pays for contracting the two ends of a
positive excursion of g. Each contraction removes a K₂,₃ summand.
-/
namespace K33e.Wheel.Profile
noncomputable section
open Classical

structure Data where
  m : ℝ
  t : ℝ → ℝ
  p : Bool → ℝ → ℝ
  g : ℝ → ℝ

structure Grid where
  pts : Finset ℝ
  last : ℝ
  start_mem : 0 ∈ pts
  last_mem : last ∈ pts
  within : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ last

structure Good (X : Grid) (A : Data) : Prop where
  start : A.t 0 = 0
  stop : A.t X.last = A.m
  wrap : ∀ i, A.p i X.last = A.p (!i) 0
  gstart : A.g 0 = 0
  gstop : A.g X.last = 0
  gpos : ∀ x ∈ X.pts, 0 ≤ A.g x
  cap : ∀ x ∈ X.pts, ∀ i, A.p i x + A.p (!i) x ≤ A.m
  sat : ∀ x ∈ X.pts, 0 < A.g x → ∀ i, A.p i x + A.p (!i) x = A.m
  lip : ∀ x ∈ X.pts, ∀ y ∈ X.pts, x ≤ y → ∀ i,
    |A.p i x - A.p i y| + |A.g x - A.g y| ≤ A.t y - A.t x

variable {X : Grid} {A : Data} {x y : ℝ}

theorem Good.mono (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts) (le : x ≤ y) :
    A.t x ≤ A.t y :=
  sub_nonneg.mp ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h.lip x hx y hy le false))

theorem Good.bounds (h : Good X A) (hx : x ∈ X.pts) : 0 ≤ A.t x ∧ A.t x ≤ A.m := by
  obtain ⟨hl,hu⟩ := X.within x hx
  exact ⟨h.start ▸ h.mono X.start_mem hx hl, h.stop ▸ h.mono hx X.last_mem hu⟩

theorem Good.cross (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts) (_le : x ≤ y) (i : Bool) :
    |A.p i x - A.p (!i) y| + |A.g x - A.g y| ≤ A.m - (A.t y - A.t x) := by
  have hb := h.lip 0 X.start_mem x hx (X.within x hx).1 i
  have hc := h.lip y hy X.last X.last_mem (X.within y hy).2 (!i)
  rw [h.wrap, Bool.not_not, h.stop, h.gstop, sub_zero, abs_of_nonneg (h.gpos y hy)] at hc
  rw [h.start, h.gstart, zero_sub, abs_neg, abs_of_nonneg (h.gpos x hx)] at hb
  have hx' := h.gpos x hx
  have hy' := h.gpos y hy
  have h1 := abs_sub_le (A.p i x) (A.p i 0) (A.p (!i) y)
  rw [abs_sub_comm (A.p i x) (A.p i 0), abs_sub_comm (A.p i 0) (A.p (!i) y)] at h1
  have h2 := abs_le.mpr (show -(A.g x+A.g y) ≤ A.g x-A.g y ∧ A.g x-A.g y ≤ A.g x+A.g y by
    constructor <;> linarith)
  linarith

structure Excursion (X : Grid) (A : Data) where
  l : ℝ
  r : ℝ
  lmem : l ∈ X.pts
  rmem : r ∈ X.pts
  lzero : A.g l = 0
  rzero : A.g r = 0
  peak : ℝ
  pmem : peak ∈ X.pts
  before : l < peak
  after : peak < r
  pos : 0 < A.g peak
  floor : ∀ x ∈ X.pts, l < x → x < r → A.g peak ≤ A.g x

def support (X : Grid) (A : Data) := X.pts.filter (fun x => 0 < A.g x)

theorem excursion (h : Good X A) (hne : (support X A).Nonempty) :
    Nonempty (Excursion X A) := by
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image (support X A) A.g hne
  obtain ⟨hpm,hp'⟩ := Finset.mem_filter.mp hp
  let L := X.pts.filter (fun x => x ≤ p ∧ A.g x = 0)
  let R := X.pts.filter (fun x => p ≤ x ∧ A.g x = 0)
  have hl : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨X.start_mem,(X.within _ hpm).1,h.gstart⟩⟩
  have hr : R.Nonempty := ⟨X.last,Finset.mem_filter.mpr ⟨X.last_mem,(X.within _ hpm).2,h.gstop⟩⟩
  obtain ⟨hml,hle,hlz⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  obtain ⟨hmr,hre,hrz⟩ := Finset.mem_filter.mp (R.min'_mem hr)
  have ll : L.max' hl < p := hle.lt_of_ne (by intro he; rw [he] at hlz; linarith)
  have rr : p < R.min' hr := hre.lt_of_ne (by intro he; rw [← he] at hrz; linarith)
  refine ⟨⟨_,_,hml,hmr,hlz,hrz,p,hpm,ll,rr,hp',?_⟩⟩
  intro x hx x1 x2
  apply hmin
  apply Finset.mem_filter.mpr
  refine ⟨hx,(h.gpos x hx).lt_of_ne ?_⟩
  intro hz
  rcases le_total x p with xp|px
  · exact x1.not_ge (Finset.le_max' L x (Finset.mem_filter.mpr ⟨hx,xp,hz.symm⟩))
  · exact x2.not_ge (Finset.min'_le R x (Finset.mem_filter.mpr ⟨hx,px,hz.symm⟩))

namespace Excursion

variable (e : Excursion X A)

def drop (x : ℝ) := if e.l < x ∧ x < e.r then A.g e.peak else 0

def shift (x : ℝ) := if x ≤ e.l then 0 else if x < e.r then A.g e.peak else 2*A.g e.peak

def peel : Data where
  m := A.m - 2*A.g e.peak
  t x := A.t x - e.shift x
  p i x := A.p i x - A.g e.peak
  g x := A.g x - e.drop x

theorem lower (h : Good X A) (hx : x ∈ X.pts) : 0 ≤ e.drop x ∧ e.drop x ≤ A.g x := by
  unfold drop
  split
  · rename_i h
    exact ⟨e.pos.le, e.floor _ hx h.1 h.2⟩
  · exact ⟨le_rfl, h.gpos _ hx⟩

theorem drop_before (hx : x ≤ e.l) : e.drop x = 0 := by simp [drop, not_lt.mpr hx]
theorem drop_after (hx : e.r ≤ x) : e.drop x = 0 := by simp [drop, not_lt.mpr hx]
theorem shift_before (hx : x ≤ e.l) : e.shift x = 0 := by simp [shift, hx]
theorem shift_after (hx : e.r ≤ x) : e.shift x = 2*A.g e.peak := by
  have xl := e.before.trans_le (e.after.le.trans hx)
  simp [shift, not_lt.mpr hx, not_le.mpr xl]

private def Bound (e : Excursion X A) (i : Bool) (x y : ℝ) :=
  |A.p i x - A.p i y| + |e.peel.g x - e.peel.g y| ≤ e.peel.t y - e.peel.t x

private theorem join {z : ℝ} {i : Bool} (h1 : e.Bound i x z) (h2 : e.Bound i z y) :
    e.Bound i x y := by
  unfold Bound at *
  linarith [abs_sub_le (A.p i x) (A.p i z) (A.p i y),
    abs_sub_le (e.peel.g x) (e.peel.g z) (e.peel.g y)]

private theorem same (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts) (le : x ≤ y)
    (i : Bool) (hd : e.drop x = e.drop y) (hs : e.shift x = e.shift y) : e.Bound i x y := by
  simp only [Bound, peel, hd, hs, sub_sub_sub_cancel_right]
  exact h.lip x hx y hy le i

private theorem up (h : Good X A) (hx : x ∈ X.pts) (lo : e.l < x) (hi : x < e.r)
    (i : Bool) : e.Bound i e.l x := by
  have hg := h.lip e.l e.lmem x hx lo.le i
  rw [e.lzero, zero_sub, abs_neg, abs_of_nonneg (h.gpos _ hx)] at hg
  have hi' := e.floor x hx lo hi
  have hd : e.drop x = A.g e.peak := if_pos ⟨lo,hi⟩
  have hs : e.shift x = A.g e.peak := by simp [shift, not_le.mpr lo, hi]
  simp only [Bound, peel, hd, hs, e.lzero, e.drop_before le_rfl, e.shift_before le_rfl,
    sub_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hi')]
  linarith

private theorem down (h : Good X A) (hx : x ∈ X.pts) (lo : e.l < x) (hi : x < e.r)
    (i : Bool) : e.Bound i x e.r := by
  have hg := h.lip x hx e.r e.rmem hi.le i
  rw [e.rzero, sub_zero, abs_of_nonneg (h.gpos _ hx)] at hg
  have hi' := e.floor x hx lo hi
  have hd : e.drop x = A.g e.peak := if_pos ⟨lo,hi⟩
  have hs : e.shift x = A.g e.peak := by simp [shift, not_le.mpr lo, hi]
  simp only [Bound, peel, hd, hs, e.rzero, e.drop_after le_rfl, e.shift_after le_rfl,
    sub_zero, abs_of_nonneg (sub_nonneg.mpr hi')]
  linarith

private theorem bound (h : Good X A) (hx : x ∈ X.pts) (hy : y ∈ X.pts) (le : x ≤ y)
    (i : Bool) : e.Bound i x y := by
  by_cases yl : y ≤ e.l
  · exact e.same h hx hy le i (by rw [e.drop_before yl, e.drop_before (le.trans yl)])
      (by rw [e.shift_before yl, e.shift_before (le.trans yl)])
  by_cases xr : e.r ≤ x
  · exact e.same h hx hy le i (by rw [e.drop_after xr, e.drop_after (xr.trans le)])
      (by rw [e.shift_after xr, e.shift_after (xr.trans le)])
  have a (xl : x ≤ e.l) := e.same h hx e.lmem xl i
    (by rw [e.drop_before xl, e.drop_before le_rfl])
    (by rw [e.shift_before xl, e.shift_before le_rfl])
  have b (yr : e.r ≤ y) := e.same h e.rmem hy yr i
    (by rw [e.drop_after yr, e.drop_after le_rfl])
    (by rw [e.shift_after yr, e.shift_after le_rfl])
  rcases le_or_gt x e.l with xl | xl <;> rcases le_or_gt e.r y with yr | yr
  · exact e.join (a xl) (e.join (e.up h e.pmem e.before e.after i)
      (e.join (e.down h e.pmem e.before e.after i) (b yr)))
  · exact e.join (a xl) (e.up h hy (lt_of_not_ge yl) yr i)
  · exact e.join (e.down h hx xl (lt_of_not_ge xr) i) (b yr)
  · exact e.same h hx hy le i (by simp [drop, xl, lt_of_not_ge xr, lt_of_not_ge yl, yr])
      (by simp [shift, not_le.mpr xl, lt_of_not_ge xr, yl, yr])

theorem good (h : Good X A) : Good X e.peel := by
  have hl := (X.within e.l e.lmem).1
  have hr := (X.within e.r e.rmem).2
  constructor
  · simp [peel, h.start, e.shift_before hl]
  · simp [peel, h.stop, e.shift_after hr]
  · intro i; simp [peel, h.wrap]
  · simp [peel, h.gstart, e.drop_before hl]
  · simp [peel, h.gstop, e.drop_after hr]
  · intro x hx
    exact sub_nonneg.mpr (e.lower h hx).2
  · intro x hx i
    simp only [peel]
    linarith [h.cap x hx i]
  · intro x hx hg i
    have hx' : 0 < A.g x := lt_of_le_of_lt (e.lower h hx).1 (sub_pos.mp hg)
    simp only [peel]
    linarith [h.sat x hx hx' i]
  · intro x hx y hy le i
    have hi := e.bound h hx hy le i
    simp only [peel, sub_sub_sub_cancel_right, Bound] at hi ⊢
    exact hi

theorem smaller : (support X e.peel).card < (support X A).card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    have hd : 0 ≤ e.drop x := by unfold drop; split; exact e.pos.le; exact le_rfl
    exact lt_of_le_of_lt hd (sub_pos.mp hg)
  · intro h
    have hp := h (show e.peak ∈ support X A from Finset.mem_filter.mpr ⟨e.pmem,e.pos⟩)
    simp [support, peel, drop, e.before, e.after] at hp

end Excursion

abbrev Vertex := Bool × ℝ

def Data.rad (A : Data) (x : Vertex) := A.p x.1 x.2 + A.g x.2

def Data.arc (A : Data) (x y : Vertex) :=
  if x.1 = y.1 then |A.t x.2 - A.t y.2| else A.m - |A.t x.2 - A.t y.2|

def Data.dist (A : Data) (x y : Vertex) :=
  min (A.arc x y) (A.p x.1 x.2 + A.p y.1 y.2)

def Decomposes (X : Grid) (A : Data) :=
  ∃ ts : List (Term (Option Vertex) ℝ), (∀ z ∈ ts, PureTerm none z) ∧
    (∀ x : Vertex, x.2 ∈ X.pts → sumDist ts (some x) none = A.rad x) ∧
    ∀ x : Vertex, x.2 ∈ X.pts → ∀ y : Vertex, y.2 ∈ X.pts →
      sumDist ts (some x) (some y) = A.dist x y

structure Projection {V : Type} (vs : List V) (m : ℝ) (t p : V → ℝ) where
  X : Grid
  A : Data
  good : Good X A
  pos : ∀ x ∈ X.pts, ∀ i, 0 ≤ A.p i x
  f : V → Vertex
  mem : ∀ x ∈ vs, (f x).2 ∈ X.pts
  extra : ℝ
  extra_nonneg : 0 ≤ extra
  rad : ∀ x ∈ vs, A.rad (f x) + extra = p x
  dist : ∀ x ∈ vs, ∀ y ∈ vs, A.dist (f x) (f y) =
    min (Theta.circleDist m (t x) (t y)) (p x + p y)

theorem Data.arc_symm (A : Data) (x y : Vertex) : A.arc x y = A.arc y x := by
  unfold Data.arc
  rw [abs_sub_comm]
  split_ifs <;> grind

theorem Data.dist_symm (A : Data) (x y : Vertex) : A.dist x y = A.dist y x := by
  rw [Data.dist, Data.dist, A.arc_symm x y, add_comm]

theorem Good.spokes {x y : Vertex} (h : Good X A) (hx : x.2 ∈ X.pts) (hy : y.2 ∈ X.pts) :
    |A.p x.1 x.2 - A.p y.1 y.2| ≤ A.arc x y := by
  have aux (u v : Vertex) (hu : u.2 ∈ X.pts) (hv : v.2 ∈ X.pts) (le : u.2 ≤ v.2) :
      |A.p u.1 u.2 - A.p v.1 v.2| ≤ A.arc u v := by
    have ha := abs_nonneg (A.g u.2 - A.g v.2)
    rw [Data.arc, abs_of_nonpos (sub_nonpos.mpr (h.mono hu hv le))]
    split
    · rename_i e
      rw [← e]
      linarith [h.lip _ hu _ hv le u.1]
    · rename_i e
      have he : v.1 = !u.1 := by cases h1 : u.1 <;> cases h2 : v.1 <;> simp_all
      rw [he]
      linarith [h.cross hu hv le u.1]
  rcases le_total x.2 y.2 with le|le
  · exact aux x y hx hy le
  · rw [abs_sub_comm, A.arc_symm]
    exact aux y x hy hx le

theorem Good.saturated {x y : Vertex} (h : Good X A)
    (hx : x.2 ∈ X.pts) (hy : y.2 ∈ X.pts)
    (sat : A.p x.1 x.2 + A.p (!x.1) x.2 = A.m) :
    A.arc x y ≤ A.p x.1 x.2 + A.p y.1 y.2 := by
  have hn := h.spokes (x := (!x.1,x.2)) (y := y) hx hy
  have eq : A.arc (!x.1,x.2) y = A.m - A.arc x y := by
    unfold Data.arc
    cases h1 : x.1 <;> cases h2 : y.1 <;> simp
  rw [eq] at hn
  have := (abs_le.mp hn).2
  dsimp only at this
  linarith

end
end K33e.Wheel.Profile
