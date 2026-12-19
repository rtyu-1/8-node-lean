import K33e.Small.FiveAtoms

/-!
# Diameter certificates for all pseudometrics on at most five points

Apply the checked ten-coordinate cone calculation to a five-label metric.
Realize each final generator by its explicit unit-weight holes, and combine
the resulting witnesses. Restriction to a smaller set of labels is allowed.
-/
namespace K33e.Five
open Lean.Grind Protection
open Classical
noncomputable section

attribute [local instance] Ring.intCast

theorem all_nodes : ∀ x : Node, x ∈ nodes := by decide +kernel

private theorem subsets_filter (f : Node → Bool) (xs : List Node) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    rw [List.filter_cons, subsets]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))
    · exact List.mem_append.mpr (.inl ih)

private theorem credit_perm (a : Atom) {xs ys : List Node} (h : xs.Perm ys) :
    a.credit xs = a.credit ys := by
  have e : (fun H : List Node => xs.any (fun x => H.contains x)) =
      (fun H : List Node => ys.any (fun x => H.contains x)) := by
    funext H
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, h.mem_iff]
  unfold Atom.credit
  rw [e, total_perm h]

private theorem atom_spec {i : Nat} (hi : i ∈ rays30) :
    (∀ x, 0 ≤ (atom i).tax x) ∧
    (∀ x y, x ≠ y → (atom i).pair x y = pick (table i) x y) ∧
    ∀ xs : List Node, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs,
      pick (table i) x y ≤ (atom i).credit xs := by
  have h := List.all_eq_true.mp checked_atoms i hi
  simp only [Atom.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  refine ⟨fun x => (h.1 x (all_nodes x)).1, ?_, ?_⟩
  · intro x y n
    exact ((h.1 x (all_nodes x)).2 y (all_nodes y)).resolve_left n
  · intro xs nd x hx y hy
    let f := fun t => decide (t ∈ xs)
    have hn : nodes.Nodup := by decide
    have perm : xs.Perm (nodes.filter f) := by
      apply List.perm_iff_count.mpr
      intro t
      rw [nd.count, List.Nodup.count (hn.filter f)]
      simp only [List.mem_filter, all_nodes, true_and, f, decide_eq_true_eq]
    rw [credit_perm _ perm]
    exact h.2 _ (subsets_filter f nodes) x (perm.mem_iff.mp hx) y (perm.mem_iff.mp hy)

variable {V R : Type} [Field R]

private def regions (a : Atom) (label : V → Node) : Rows R V :=
  a.holes.map (fun h => (1, fun x => label x ∈ h))

private theorem total_cast {A : Type} (xs : List A) (f : A → Int) :
    ((total f xs : Int) : R) = total (fun x => (f x : R)) xs := by
  induction xs with
  | nil => simp only [total, Ring.intCast_zero]
  | cons x xs ih => simp only [total, Ring.intCast_add, ih]

private theorem region_count (a : Atom) (label : V → Node)
    (P : (V → Prop) → Prop) (test : List Node → Bool)
    (h : ∀ H, P (fun x => label x ∈ H) ↔ test H = true) :
    mass (regions (R := R) a label) P = (a.count test : R) := by
  unfold mass regions Atom.count
  rw [total_map, total_cast]
  apply total_congr
  intro H _
  by_cases e : test H = true
  · simp only [if_pos e, if_pos ((h H).mpr e), Ring.intCast_one]
  · simp only [if_neg e, if_neg (mt (h H).mp e), Ring.intCast_zero]

private theorem region_tax (a : Atom) (label : V → Node) (x : V) :
    lam (a.k : R) (regions a label) x = (a.tax (label x) : R) := by
  unfold lam Atom.tax
  rw [Ring.intCast_sub, region_count a label _ (fun H => H.contains (label x))]
  intro H
  simp

private theorem region_pair (a : Atom) (label : V → Node) (x y : V) :
    (a.k : R) - mass (regions a label) (fun H => H x ∧ H y) =
      (a.pair (label x) (label y) : R) := by
  unfold Atom.pair
  rw [Ring.intCast_sub, region_count a label _ (fun H => H.contains (label x) && H.contains (label y))]
  intro H
  simp

private theorem region_value (a : Atom) (label : V → Node) (xs : List V) :
    value (a.k : R) (regions a label) xs = (a.credit (xs.map label) : R) := by
  unfold value Atom.credit
  rw [Ring.intCast_sub, Ring.intCast_sub, total_map, total_cast,
    region_count a label _ (fun H => (xs.map label).any (fun t => H.contains t))]
  · have eq : lam (a.k : R) (regions a label) = fun x => (a.tax (label x) : R) :=
      funext (region_tax a label)
    rw [eq]
  · intro H
    simp

theorem pick_cast (x : Ten Int) (u v : Node) :
    pick (Ten.cast (R := R) x) u v = ((pick x u v : Int) : R) := by
  unfold pick
  split <;> first | rfl | exact Ring.intCast_zero.symm

theorem pick_plus (x y : Ten R) (t : R) (u v : Node) :
    pick (Ten.plus (Ten.scale t x) y) u v = t * pick x u v + pick y u v := by
  unfold pick
  split <;> first | rfl | simp only [Semiring.mul_zero, Semiring.add_zero]

theorem pick_zero (u v : Node) : pick (Ten.zero (A := R)) u v = 0 := by
  unfold pick
  split <;> rfl

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem pick_metric {d : Node → Node → R} (m : Metric d) :
    pick (entries d) = d := by
  have cases5 : ∀ x : Node, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  funext x y
  rcases cases5 x with rfl | rfl | rfl | rfl | rfl <;>
    rcases cases5 y with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (m.diag _).symm | exact m.sym _ _

def Good (d : V → V → R) : Prop :=
  ∃ (k : R) (r : Rows R V), (∀ h ∈ r, 0 ≤ h.1) ∧
    (∀ z, 0 ≤ lam k r z) ∧
    (∀ xs : List V, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ value k r xs) ∧
    ∀ x y, x ≠ y → Tight d k r x y

private theorem atom_good (label : V → Node) (inj : ∀ x y, label x = label y → x = y)
    (i : Nat) (hi : i ∈ rays30) :
    Good (fun x y => pick (Ten.cast (R := R) (table i)) (label x) (label y)) := by
  obtain ⟨tax, pair, diameter⟩ := atom_spec hi
  refine ⟨((atom i).k : R), regions (atom i) label, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨H, _, rfl⟩ := List.mem_map.mp hh
    exact OrderedRing.zero_le_one
  · intro z
    rw [region_tax]
    exact OrderedRing.nonneg_intCast_of_nonneg _ (tax _)
  · intro xs nd x hx y hy
    dsimp only
    rw [region_value, pick_cast]
    have h := diameter _ (List.Pairwise.map label (fun _ _ ne e => ne (inj _ _ e)) nd)
      _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [← Ring.intCast_sub]
    exact OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  · intro x y ne
    unfold Tight
    dsimp only
    rw [region_pair, pick_cast, pair _ _ (mt (inj _ _) ne)]

section Combination
omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private def combineRows (t : R) (r s : Rows R V) : Rows R V :=
  r.map (fun h => (t * h.1, h.2)) ++ s

private theorem total_mul {A : Type} (f : A → R) (xs : List A) (t : R) :
    total (fun x => t * f x) xs = t * total f xs := by
  induction xs with
  | nil => simp only [total, Semiring.mul_zero]
  | cons x xs ih => simp only [total, ih]; grind only

private theorem mass_mix (t : R) (r s : Rows R V) (P : (V → Prop) → Prop) :
    mass (combineRows t r s) P = t * mass r P + mass s P := by
  unfold mass combineRows
  rw [total_append, total_map, ← total_mul]
  congr 1
  apply total_congr
  intro h _
  by_cases e : P h.2 <;> simp only [e, if_true, if_false, Semiring.mul_zero]

private theorem tax_mix (t k l : R) (r s : Rows R V) :
    lam (t * k + l) (combineRows t r s) = fun v => t * lam k r v + lam l s v := by
  funext v
  unfold lam
  rw [mass_mix]
  grind only

private theorem value_mix (t k l : R) (r s : Rows R V) (xs : List V) :
    value (t * k + l) (combineRows t r s) xs = t * value k r xs + value l s xs := by
  unfold value
  rw [mass_mix, tax_mix, total_add (fun x => t * lam k r x) (lam l s), total_mul]
  grind only

private theorem empty_value (xs : List V) :
    value (R := R) 0 [] xs = 0 := by
  have eq : ∀ z : V, lam (R := R) 0 [] z = 0 := by
    intro z
    simp only [lam, mass, total]
    grind only
  unfold value
  have sum : total (lam (R := R) 0 []) xs = 0 := by
    induction xs <;> simp_all only [total, Semiring.add_zero]
  rw [sum]
  simp only [mass, total]
  grind only

end Combination

private theorem good_zero (V : Type) : Good (fun _ _ : V => (0 : R)) := by
  refine ⟨0, [], by simp, ?_, ?_, ?_⟩
  · intro v
    simp only [lam, mass, total]
    grind only
  · intro xs _ x _ y _
    rw [empty_value]
    exact Std.le_refl _
  · intro x y _
    simp only [Tight, mass, total]
    grind only

private theorem good_mix {d e : V → V → R} (hd : Good d) (he : Good e)
    {t : R} (ht : 0 ≤ t) : Good (fun x y => t * d x y + e x y) := by
  obtain ⟨k,r,hw,hl,hv,hq⟩ := hd
  obtain ⟨l,s,gw,gl,gv,gq⟩ := he
  refine ⟨t*k+l, combineRows t r s, ?_, ?_, ?_, ?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with hm | hs
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact OrderedRing.mul_nonneg ht (hw a ha)
    · exact gw h hs
  · intro z
    rw [tax_mix]
    have a := OrderedRing.mul_nonneg ht (hl z)
    have b := gl z
    grind only
  · intro xs nd x hx y hy
    rw [value_mix]
    exact OrderedAdd.add_le_add
      (OrderedRing.mul_le_mul_of_nonneg_left (hv xs nd x hx y hy) ht) (gv xs nd x hx y hy)
  · intro x y ne
    specialize hq x y ne
    specialize gq x y ne
    unfold Tight at *
    rw [mass_mix]
    grind only

/-- The five labels can include unused padding labels. The map from
actual vertices into the labels is injective. -/
theorem pullback {d : Node → Node → R} (m : Metric d)
    (label : V → Node) (inj : ∀ x y, label x = label y → x = y) :
    Good (fun x y => d (label x) (label y)) := by
  let C := fun w : Ten R => Good (fun x y => pick w (label x) (label y))
  have zero : C Ten.zero := by
    simp only [C, pick_zero]
    exact good_zero _
  have combine : ∀ x y t, C x → C y → 0 ≤ t → C (Ten.plus (Ten.scale t x) y) := by
    intro x y t hx hy ht
    simp only [C, pick_plus]
    exact good_mix hx hy ht
  have result := (metric_span m).in_cone C zero combine (atom_good label inj)
  simp only [C, pick_metric m] at result
  exact result

/-- All ordered-field pseudometrics on a set of at most five points
have a tight diameter certificate with nonnegative corrections. -/
theorem small_good (vs : List V) (all : ∀ x, x ∈ vs) (small : vs.length ≤ 5)
    {d : V → V → R} (m : Metric d) : Good d := by
  by_cases ex : Nonempty V
  · let p := Classical.choice ex
    have slot : ∀ x : V, ∃ i : Fin vs.length, vs.get i = x :=
      fun x => List.mem_iff_get.mp (all x)
    let label := fun x : V =>
      (⟨(Classical.choose (slot x)).val,
         Nat.lt_of_lt_of_le (Classical.choose (slot x)).isLt small⟩ : Node)
    let read := fun i : Node => if h : i.val < vs.length then vs[i.val] else p
    have left : ∀ x : V, read (label x) = x := by
      intro x
      have h := (Classical.choose (slot x)).isLt
      unfold read
      rw [dif_pos (show (label x).val < vs.length from h)]
      exact Classical.choose_spec (slot x)
    have inj : ∀ x y, label x = label y → x = y := by
      intro x y eq
      exact (left x).symm.trans ((congrArg read eq).trans (left y))
    let padded := fun x y => d (read x) (read y)
    have mp : Metric padded :=
      ⟨fun _ _ => m.nonneg _ _, fun _ => m.diag _, fun _ _ => m.sym _ _,
        fun _ _ _ => m.tri _ _ _⟩
    simpa only [padded, left] using pullback mp label inj
  · have eq : d = fun _ _ => 0 := by
      funext x
      exact False.elim (ex ⟨x⟩)
    rw [eq]
    exact good_zero _

theorem certificate (vs : List V) (all : ∀ x, x ∈ vs) (small : vs.length ≤ 5)
    {d : V → V → R} (m : Metric d) :
    ∃ (k : R) (r : Rows R V), (∀ h ∈ r, 0 ≤ h.1) ∧
      (∀ xs : List V, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ value k r xs) ∧
      ∀ x y, x ≠ y → Tight d k r x y := by
  obtain ⟨k,r,w,_,v,t⟩ := small_good vs all small m
  exact ⟨k,r,w,v,t⟩

theorem certificate_fin5 {d : Node → Node → R} (m : Metric d) :
    ∃ (k : R) (r : Rows R Node), (∀ h ∈ r, 0 ≤ h.1) ∧
      (∀ xs : List Node, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ value k r xs) ∧
      ∀ x y, x ≠ y → Tight d k r x y :=
  certificate nodes all_nodes (by decide) m

end
end K33e.Five
