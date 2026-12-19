import K33e.Small.Five
import K33e.Wheel.WheelSum
import K33e.Weights.Augmented

/-!
# Intersecting marks on at most four vertices

Whenever marked edges share an endpoint, one of the two matchings is
cheaper in *every* pseudometric, by the triangle inequality. Consequently
all probe tests add under nonnegative combinations of cut metrics. A
four-point metric is a combination of cuts by the five-point calculation
with one repeated point.
-/
namespace K33e.Protection
open Lean.Grind Wheel
noncomputable section
open Classical

variable {V R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {d e : V → V → R} {G M : Graph V}

def Overlap (u v s z : V) := u = s ∨ v = z ∨ u = z ∨ v = s

def Intersecting (M : Graph V) :=
  ∀ u v s z, M u v → M s z → Overlap u v s z

private theorem match_fixed (m : Metric d) {u v s z : V} (share : Overlap u v s z) :
    matching d u v s z =
      if u = s ∨ v = z then d u s + d v z else d u z + d v s := by
  unfold matching shorter
  by_cases eq : u = s ∨ v = z
  · rw [if_pos eq]
    have h : d u s + d v z ≤ d u z + d v s := by
      rcases eq with rfl | rfl
      · rw [m.diag]
        have := m.tri v z u
        grind only
      · rw [m.diag]
        have := m.tri u s v
        grind only
    exact if_pos h
  · rw [if_neg eq]
    have h : d u z + d v s ≤ d u s + d v z := by
      rcases share with h | h | rfl | rfl
      · exact False.elim (eq (.inl h))
      · exact False.elim (eq (.inr h))
      · rw [m.diag]
        have := m.tri v s u
        grind only
      · rw [m.diag]
        have := m.tri u z v
        grind only
    split <;> grind only

theorem matching_overlap {t : R} (ht : 0 ≤ t) (m : Metric d) (n : Metric e)
    {u v s z : V} (share : Overlap u v s z) :
    matching (blend t d e) u v s z = t * matching d u v s z + matching e u v s z := by
  rw [match_fixed (blend_metric ht m n) share, match_fixed m share, match_fixed n share]
  unfold blend
  split <;> grind only

private def Full (M : Graph V) (d : V → V → R) :=
  Metric d ∧ ∃ k r, Tests d (fun _ => True) M k r ∧ ∀ x y, Tight d k r x y

private theorem full_zero (M : Graph V) : Full M (fun _ _ => (0 : R)) := by
  have h := ready_zero (R := R) (fun _ => True) M
  refine ⟨h.metric, 0, [], h.tests, ?_⟩
  intro x y
  simp only [Tight, mass, total]
  grind only

private theorem full_mix (over : Intersecting M) (hd : Full M d) (he : Full M e)
    {t : R} (ht : 0 ≤ t) : Full M (blend t d e) := by
  obtain ⟨m,k,r,a,p⟩ := hd
  obtain ⟨n,l,s,b,q⟩ := he
  refine ⟨blend_metric ht m n, t*k+l, mix t r s, ?_, fun x y => mix_tight t (p x y) (q x y)⟩
  constructor
  · intro h hh
    rcases List.mem_append.mp hh with hm | hn
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
      exact OrderedRing.mul_nonneg ht (a.weights _ hx)
    · exact b.weights _ hn
  · intro x hx
    rw [mix_lam]
    have := OrderedRing.mul_nonneg ht (a.corrections x hx)
    have := b.corrections x hx
    grind only
  · exact fun x y _ => mix_tight t (p x y) (q x y)
  · intro xs nd ok x hx y hy
    rw [mix_value, blend]
    have := OrderedRing.mul_le_mul_of_nonneg_left (a.diameter xs nd ok x hx y hy) ht
    have := b.diameter xs nd ok x hx y hy
    grind only
  · intro xs nd ok u v huv h x hx
    rw [mix_base, mix_fee]
    unfold blend
    have := OrderedRing.mul_le_mul_of_nonneg_left (a.single xs nd ok u v huv h x hx) ht
    have := b.single xs nd ok u v huv h x hx
    grind only
  · intro xs nd ok u v huv h w z hwz g
    have hb := matching_overlap ht m n (over u v w z huv hwz)
    unfold matching at hb
    rw [hb, mix_base, mix_fee, mix_fee]
    unfold blend
    have := OrderedRing.mul_le_mul_of_nonneg_left (a.pair xs nd ok u v huv h w z hwz g) ht
    have := b.pair xs nd ok u v huv h w z hwz g
    grind only

attribute [local instance] Ring.intCast Semiring.natCast

private theorem full_cut (M : Graph V) (φ : V → Nat) (colors : ∀ x, φ x = 0 ∨ φ x = 1) :
    Full M (distance R .cut φ) := by
  have all : ∀ x y, (φ x, φ y) ∈ rim .cut := by
    intro x y
    rcases colors x with h | h <;> rcases colors y with g | g <;> rw [h, g] <;> decide
  have layout : Layout .cut φ (fun _ => True) M := by
    refine ⟨?_, ?_, fun x y _ => all x y⟩
    · intro x
      rcases colors x with h | h <;> rw [h] <;> decide
    · intro x y _ _ ne
      exact False.elim (ne rfl)
  exact ⟨row_metric layout, _, _, row_tests layout,
    fun x y => row_tight (List.mem_append.mpr (.inl (all x y)))⟩

open K33e.Five (Node Ten pick table rays30 entries)

private def color (i : Nat) (x : Node) : Nat :=
  if x ∈ ((Five.atom i).holes.headD []) then 1 else 0

/-- Each non-cut generator separates the repeated labels 3 and 4. -/
private theorem four_check :
    rays30.all (fun i => decide (0 < (table i).j) ||
      Five.nodes.all (fun x => Five.nodes.all (fun y =>
        decide (pick (table i) x y = Int.ofNat (Wheel.d .cut (color i x) (color i y)))))) := by
  decide +kernel

private def Four (M : Graph V) (label : V → Node) (w : Ten R) :=
  0 ≤ w.j ∧ (w.j = 0 → Full M (fun x y => pick w (label x) (label y)))

private theorem four_atom (M : Graph V) (label : V → Node) (i : Nat) (hi : i ∈ rays30) :
    Four (R := R) M label (Ten.cast (table i)) := by
  have h := List.all_eq_true.mp four_check i hi
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with pos | cut
  · have hp : 0 < ((table i).j : R) := OrderedRing.pos_intCast_of_pos _ pos
    exact ⟨Preorder.le_of_lt hp, fun eq => False.elim (Preorder.ne_of_gt hp eq)⟩
  · have hn : 0 ≤ (table i).j := by
      have e := cut 3 (Five.all_nodes _) 4 (Five.all_nodes _)
      change (table i).j = _ at e
      rw [e]
      exact Int.natCast_nonneg _
    refine ⟨OrderedRing.nonneg_intCast_of_nonneg _ hn, fun _ => ?_⟩
    have eq : (fun x y => pick (Ten.cast (R := R) (table i)) (label x) (label y)) =
        distance R .cut (fun x => color i (label x)) := by
      funext x y
      rw [Five.pick_cast, cut _ (Five.all_nodes _) _ (Five.all_nodes _)]
      exact Ring.intCast_natCast _
    rw [eq]
    apply full_cut
    intro x
    unfold color
    split <;> simp

private theorem four_mix (over : Intersecting M) (label : V → Node)
    (x y : Ten R) (t : R) (hx : Four M label x) (hy : Four M label y) (ht : 0 ≤ t) :
    Four M label (Ten.plus (Ten.scale t x) y) := by
  have hp := OrderedRing.mul_nonneg ht hx.1
  have hq := hy.1
  simp only [Four, Five.pick_plus]
  simp only [Ten.plus, Ten.scale]
  constructor
  · grind only
  intro eq
  have hzero : y.j = 0 := by grind only
  by_cases e : t = 0
  · simp only [e, Semiring.zero_mul, AddCommMonoid.zero_add]
    exact hy.2 hzero
  · have xzero : x.j = 0 := by
      have hz : t * x.j = 0 := by grind only
      exact (Field.of_mul_eq_zero hz).resolve_left e
    exact full_mix over (hx.2 xzero) (hy.2 hzero) ht

private theorem full_pullback (over : Intersecting M) (label : V → Node)
    {D : Node → Node → R} (m : Metric D) (repeat34 : D 3 4 = 0) :
    Full M (fun x y => D (label x) (label y)) := by
  have z : Four (R := R) M label Ten.zero := by
    exact ⟨Std.le_refl _, fun _ => by simp only [Five.pick_zero]; exact full_zero _⟩
  have h := (Five.metric_span m).in_cone (Four M label) z
    (four_mix over label) (four_atom M label)
  have f := h.2 repeat34
  rw [Five.pick_metric m] at f
  exact f

private theorem overlap_three (xs : List V) (small : xs.length ≤ 3)
    (loop : Loopless M) (within : ∀ u v, M u v → u ∈ xs ∧ v ∈ xs) : Intersecting M := by
  intro u v s z e f
  obtain ⟨hu,hv⟩ := within u v e
  obtain ⟨hs,hz⟩ := within s z f
  have n : u ≠ v := by rintro rfl; exact loop u e
  have n' : s ≠ z := by rintro rfl; exact loop s f
  unfold Overlap
  match xs with
  | [] => contradiction
  | [_] | [_,_] | [_,_,_] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hs hz
    grind only
  | _ :: _ :: _ :: _ :: _ => simp at small

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Labels from a local block may live in a larger ambient vertex type.
Only the distances between old vertices in the block enter the tests. -/
private theorem tests_restrict {S : V → Prop} {r : Rows R V} {k : R}
    (a : Tests d (fun _ => True) M k r)
    (within : ∀ u v, M u v → S u ∧ S v)
    (agree : ∀ u v, S u → S v → d u v = e u v) :
    Tests e S M k r := by
  have sameFee : ∀ xs u v, M u v → fee d xs u v = fee e xs u v := by
    intro xs u v h
    rw [fee, fee, agree u v (within u v h).1 (within u v h).2]
  refine ⟨a.weights, fun x _ => a.corrections x trivial, ?_, ?_, ?_, ?_⟩
  · intro x y edge
    unfold Tight
    rw [← agree x y (within x y edge).1 (within x y edge).2]
    exact a.tight x y edge
  · intro xs nd ok x hx y hy
    rw [← agree x y (ok x hx) (ok y hy)]
    exact a.diameter xs nd (fun _ _ => trivial) x hx y hy
  · intro xs nd ok u v edge h x hx
    obtain ⟨hu,hv⟩ := within u v edge
    rw [← agree u v hu hv, ← agree u x hu (ok x hx), ← agree v x hv (ok x hx),
        ← sameFee xs u v edge]
    exact a.single xs nd (fun _ _ => trivial) u v edge h x hx
  · intro xs nd _ u v edge h s z other g
    obtain ⟨hu,hv⟩ := within u v edge
    obtain ⟨hs,hz⟩ := within s z other
    rw [← agree u v hu hv, ← agree s z hs hz, ← agree u s hu hs, ← agree v z hv hz,
        ← agree u z hu hz, ← agree v s hv hs, ← sameFee xs u v edge, ← sameFee xs s z other]
    exact a.pair xs nd (fun _ _ => trivial) u v edge h s z other g

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem metric_pull {W : Type} (m : Metric d) (read : W → V) :
    Metric (fun x y => d (read x) (read y)) :=
  ⟨fun _ _ => m.nonneg _ _, fun _ => m.diag _, fun _ _ => m.sym _ _,
    fun _ _ _ => m.tri _ _ _⟩

/-- A triangle in an arbitrary ambient metric, with every side marked.
Coinciding vertices are permitted. -/
theorem joint_three (m : Metric d) (a b c : V) :
    ∃ k r, Joint d (fun x => x = a ∨ x = b ∨ x = c)
      (fun x y => (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧ x ≠ y) k r := by
  let S := fun x => x = a ∨ x = b ∨ x = c
  let H := fun x y => S x ∧ S y ∧ x ≠ y
  have over : Intersecting H := by
    apply overlap_three [a,b,c] (by simp) (fun x h => h.2.2 rfl)
    intro x y h
    simpa [S] using And.intro h.1 h.2.1
  let read := fun i : Node => if i = 0 then a else if i = 1 then b else c
  let label := fun x : V => if x = a then (0 : Node) else if x = b then 1 else 2
  have left : ∀ x, S x → read (label x) = x := by
    intro x h
    unfold label
    split
    · next e => exact e.symm
    split
    · next e => exact e.symm
    · unfold S at h
      change c = x
      grind only
  have eq : d (read 3) (read 4) = 0 := m.diag c
  obtain ⟨_, k, r, tests, _⟩ := full_pullback over label (metric_pull m read) eq
  have localTest : Tests d S H k r := by
    apply tests_restrict tests (fun _ _ h => ⟨h.1, h.2.1⟩)
    intro x y hx hy
    dsimp only
    rw [left x hx, left y hy]
  exact ⟨k, r, localTest.joint m⟩

theorem Certified.four (small : AtMost V 4) (m : Metric d) (G M : Graph V)
    (over : Intersecting M) : Certified d G M := by
  have h : Full M d := by
    by_cases ex : Nonempty V
    · obtain ⟨vs, size, all⟩ := small
      let p := Classical.choice ex
      have slot : ∀ x : V, ∃ i : Fin vs.length, vs.get i = x :=
        fun x => List.mem_iff_get.mp (all x)
      let label := fun x : V =>
        (⟨(Classical.choose (slot x)).val,
          Nat.lt_of_lt_of_le (Classical.choose (slot x)).isLt (Nat.le_trans size (by decide))⟩ : Node)
      let get := fun i : Node => if h : i.val < vs.length then vs[i.val] else p
      let read := fun i : Node => if i = 4 then get 3 else get i
      have left : ∀ x : V, read (label x) = x := by
        intro x
        have h : (label x).val < vs.length := (Classical.choose (slot x)).isLt
        have ne : label x ≠ 4 := by omega
        unfold read get
        rw [if_neg ne, dif_pos h]
        exact Classical.choose_spec (slot x)
      have eq : d (read 3) (read 4) = 0 := m.diag (get 3)
      simpa only [left] using full_pullback over label (metric_pull m read) eq
    · have eq : d = fun _ _ => 0 := by
        funext x
        exact False.elim (ex ⟨x⟩)
      rw [eq]
      exact full_zero M
  obtain ⟨_,k,r,tests,tight⟩ := h
  exact ⟨k,r,tests.joint m,fun x y _ _ => tight x y⟩

theorem Certified.small (small : AtMost V 3) (m : Metric d) (G M : Graph V)
    (loop : Loopless G) (sub : ∀ ⦃x y⦄, M x y → G x y) : Certified d G M := by
  obtain ⟨xs,h,all⟩ := small
  exact Certified.four ⟨xs,Nat.le_trans h (by decide),all⟩ m G M
    (overlap_three xs h (fun x e => loop x (sub e)) (fun _ _ _ => ⟨all _, all _⟩))

private def fourLabels : List (Fin 4) := [0,1,2,3]

private theorem cover4 (f : Fin 4 → V) (surj : ∀ x, ∃ i, f i = x) : AtMost V 4 := by
  refine ⟨fourLabels.map f, by rw [List.length_map]; decide, ?_⟩
  intro x
  obtain ⟨i,rfl⟩ := surj x
  exact List.mem_map_of_mem ((by decide : ∀ i, i ∈ fourLabels) i)

theorem Certified.k4_triangle (m : Metric d) (G M : Graph V)
    (f : Fin 4 → V) (surj : ∀ x, ∃ i, f i = x) (loop : Loopless M)
    (marks : ∃ i, ∀ x y, M (f x) (f y) → x ≠ i ∧ y ≠ i) : Certified d G M := by
  obtain ⟨i, hi⟩ := marks
  apply Certified.four (cover4 f surj) m
  apply overlap_three ((fourLabels.erase i).map f) _ loop
  · intro x y h
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    obtain ⟨ha,hb⟩ := hi a b h
    have all : ∀ i, i ∈ fourLabels := by decide
    exact ⟨List.mem_map_of_mem ((List.mem_erase_of_ne ha).mpr (all a)),
      List.mem_map_of_mem ((List.mem_erase_of_ne hb).mpr (all b))⟩
  · rw [List.length_map]
    exact (by decide : ∀ i, (fourLabels.erase i).length ≤ 3) i

theorem Certified.k4_star (m : Metric d) (G M : Graph V)
    (f : Fin 4 → V) (surj : ∀ x, ∃ i, f i = x)
    (marks : ∃ i, ∀ x y, M (f x) (f y) → x = i ∨ y = i) : Certified d G M := by
  obtain ⟨i, hi⟩ := marks
  apply Certified.four (cover4 f surj) m
  intro u v s z e g
  obtain ⟨a,rfl⟩ := surj u
  obtain ⟨b,rfl⟩ := surj v
  obtain ⟨c,rfl⟩ := surj s
  obtain ⟨j,rfl⟩ := surj z
  have p := hi a b e
  have q := hi c j g
  unfold Overlap
  grind only

end
end K33e.Protection
