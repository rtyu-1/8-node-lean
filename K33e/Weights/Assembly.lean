import K33e.Weights.Joint

/-!
# Merging simultaneously protected sets

At a joint, assign each probe to a side containing its marked edge. For
every lifted old row its incidence with a probe on the other side is
exactly the incidence with *both* ends of the seam. Thus it absorbs all
foreign probes when it absorbs the other side. The new two-point rows
charge only their own side. The merged coefficients are fixed before any
of the probes or diameter tests are chosen.
-/
namespace K33e.Protection
open Lean.Grind Std Point
noncomputable section
open Classical

variable {V R : Type} {S T : V → Prop} {E G : V → V → Prop} {u v x y : V}
  {d : V → V → R} {k l : R} {r s : Rows R V} {a b : List (Point V R)}

structure Patch (d : V → V → R) (S T : V → Prop) (E G : V → V → Prop) (u v : V) : Prop where
  left : Seam d S E u v
  right : Seam d T G u v
  common : ∀ z, S z → T z → z = u ∨ z = v
  insideL : ∀ x y, E x y → S x ∧ S y ∧ x ≠ y
  insideR : ∀ x y, G x y → T x ∧ T y ∧ x ≠ y

theorem Patch.flip (h : Patch d S T E G u v) : Patch d T S G E u v :=
  ⟨h.right, h.left, fun z ht hs => h.common z hs ht, h.insideR, h.insideL⟩

def spread (S : V → Prop) (u v : V) (H : V → Prop) (z : V) : Prop :=
  if S z then H z else H u ∧ H v

def raiseRows (S : V → Prop) (u v : V) (r : Rows R V) : Rows R V :=
  r.map fun h => (h.1, spread S u v h.2)

def amalgamate (S T : V → Prop) (u v : V) (r s : Rows R V) : Rows R V :=
  raiseRows S u v r ++ raiseRows T u v s

theorem Patch.foreign (h : Patch d S T E G u v) (H : V → Prop) (hx : S x)
    (hy : S y) (ne : x ≠ y) :
    spread T u v H x ∧ spread T u v H y ↔ H u ∧ H v := by
  have hx' := h.common x hx
  have hy' := h.common y hy
  unfold spread
  split <;> split <;> grind only

variable [CommRing R]

theorem mass_amalgamate (S T : V → Prop) (u v : V) (r s : Rows R V)
    (p : (V → Prop) → Prop) :
    mass (amalgamate S T u v r s) p =
      mass r (fun H => p (spread S u v H)) + mass s (fun H => p (spread T u v H)) := by
  unfold mass amalgamate raiseRows
  rw [total_append, total_map, total_map]

theorem lam_common (S T : V → Prop) (u v : V) (r s : Rows R V) (k l L : R)
    (hs : S x) (ht : T x) :
    lam (k + l - L) (amalgamate S T u v r s) x = lam k r x + lam l s x + L := by
  unfold lam
  rw [mass_amalgamate]
  simp only [spread, if_pos hs, if_pos ht]
  grind only

theorem lam_left (right : Tight d l s u v) (k : R) (r : Rows R V)
    (hs : S x) (ht : ¬T x) :
    lam (k + l - d u v) (amalgamate S T u v r s) x = lam k r x := by
  unfold lam
  rw [mass_amalgamate]
  simp only [spread, if_pos hs, if_neg ht]
  unfold Tight at right
  grind only

theorem lam_right (left : Tight d k r u v) (l : R) (s : Rows R V)
    (ht : T x) (hs : ¬S x) :
    lam (k + l - d u v) (amalgamate S T u v r s) x = lam l s x := by
  unfold lam
  rw [mass_amalgamate]
  simp only [spread, if_neg hs, if_pos ht]
  unfold Tight at left
  grind only

theorem Patch.tight_left (h : Patch d S T E G u v) (right : Tight d l s u v)
    (hx : S x) (hy : S y) (ne : x ≠ y) (e : Tight d k r x y) :
    Tight d (k + l - d u v) (amalgamate S T u v r s) x y := by
  unfold Tight at *
  rw [mass_amalgamate]
  have g := mass_congr s (fun H => h.foreign H hx hy ne)
  rw [g]
  simp only [spread, if_pos hx, if_pos hy]
  grind only

theorem Patch.tight_right (h : Patch d S T E G u v) (left : Tight d k r u v)
    (hx : T x) (hy : T y) (ne : x ≠ y) (e : Tight d l s x y) :
    Tight d (k + l - d u v) (amalgamate S T u v r s) x y := by
  unfold Tight at *
  rw [mass_amalgamate]
  have g := mass_congr r (fun H => h.flip.foreign H hx hy ne)
  rw [g]
  simp only [spread, if_pos hx, if_pos hy]
  grind only

def bonus (r : Rows R V) (u v : V) (t b : List (Point V R)) :=
  if b = [] then 0 else unhit r u v t

omit [CommRing R] in
theorem hit_append (a b : List (Point V R)) (H : V → Prop) :
    hit (a ++ b) H ↔ hit a H ∨ hit b H := by
  simp only [hit, List.mem_append]
  grind only

omit [CommRing R] in
theorem hit_poles (a : List (Point V R)) (H : V → Prop) (u v : V) (i j : Bool) :
    hit (poles u v i j ++ a) H ↔ (H u ∧ i) ∨ (H v ∧ j) ∨ hit a H := by
  rw [hit_append]
  simp only [hit, mem_poles]
  constructor
  · rintro (⟨p, hp, h⟩ | h)
    · rcases hp with ⟨rfl, a⟩ | ⟨rfl, a⟩
      · exact .inl ⟨h, a⟩
      · exact .inr (.inl ⟨h, a⟩)
    · exact .inr (.inr h)
  · rintro (⟨h, a⟩ | ⟨h, a⟩ | h)
    · exact .inl ⟨old u, .inl ⟨rfl, a⟩, h⟩
    · exact .inl ⟨old v, .inr ⟨rfl, a⟩, h⟩
    · exact .inr h

variable [LE R]
theorem Private.external (h : Private d S E u v a) (patch : Patch d S T E G u v)
    (hx : old x ∈ a) : ¬T x := by
  intro ht
  have hs : S x := h.ok _ hx
  rcases patch.common x hs ht with rfl|rfl
  · exact h.left hx
  · exact h.right hx

theorem Private.sees_spread (h : Private d S E u v a) (H : V → Prop) (p : Point V R)
    (hp : p ∈ a) : sees (spread S u v H) p ↔ sees H p := by
  have ok := h.ok p hp
  cases p with
  | old x =>
    have hs : S x := ok
    simp [sees, spread, hs]
  | probe i x y z =>
    simp only [Allowed] at ok
    simp [sees, spread, ok.1, ok.2.1]

theorem Private.sees_foreign (h : Private d S E u v a) (patch : Patch d S T E G u v)
    (H : V → Prop) (p : Point V R) (hp : p ∈ a) :
    sees (spread T u v H) p ↔ H u ∧ H v := by
  cases p with
  | old x => simp [sees, spread, h.external patch hp]
  | probe i x y z =>
    have ok := h.ok _ hp
    simp only [Allowed] at ok
    exact patch.foreign H ok.1 ok.2.1 ok.2.2.2.1

theorem Patch.hit_spread (h : Patch d S T E G u v)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (H : V → Prop) (i j : Bool) :
    hit (poles u v i j ++ (a ++ b)) (spread S u v H) ↔
      hit (poles u v i j ++ a) H ∨ ((H u ∧ H v) ∧ b ≠ []) := by
  have own : hit a (spread S u v H) ↔ hit a H := by
    unfold hit
    exact exists_congr fun p => and_congr_right fun hp => ha.sees_spread H p hp
  have foreign : hit b (spread S u v H) ↔ (H u ∧ H v) ∧ b ≠ [] := by
    constructor
    · rintro ⟨p, hp, hh⟩
      exact ⟨(hb.sees_foreign h.flip H p hp).mp hh, List.ne_nil_of_mem hp⟩
    · rintro ⟨hc, ne⟩
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil b ne
      exact ⟨p, hp, (hb.sees_foreign h.flip H p hp).mpr hc⟩
  rw [hit_poles, hit_poles, hit_append, own, foreign]
  simp [spread, h.left.first, h.left.second, _root_.or_assoc]

omit [LE R] in
theorem mass_bonus (r : Rows R V) (u v : V) (a b : List (Point V R)) :
    mass r (fun H => hit a H ∨ ((H u ∧ H v) ∧ b ≠ [])) =
      mass r (hit a) + bonus r u v a b := by
  rw [mass_union]
  by_cases h : b = []
  · simp [bonus, h, mass_false]
  · simp [bonus, h, unhit]

theorem Patch.merge_hits (patch : Patch d S T E G u v)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (r s : Rows R V) (i j : Bool) :
    mass (amalgamate S T u v r s) (hit (poles u v i j ++ (a ++ b))) =
      (mass r (hit (poles u v i j ++ a)) + bonus r u v (poles u v i j ++ a) b) +
      (mass s (hit (poles u v i j ++ b)) + bonus s u v (poles u v i j ++ b) a) := by
  rw [mass_amalgamate, ← mass_bonus, ← mass_bonus]
  congr 1
  · exact mass_congr r fun H => patch.hit_spread ha hb H i j
  · apply mass_congr
    intro H
    rw [← patch.flip.hit_spread hb ha H i j]
    simp only [hit_append]
    grind only

theorem Patch.changes_left (h : Patch d S T E G u v)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (right : Tight d l s u v) (k : R) (r : Rows R V) (c : List (Point V R)) :
    total (change d (k + l - d u v) (amalgamate S T u v r s) (c ++ (a ++ b))) a =
      total (change d k r (c ++ a)) a := by
  apply total_congr
  intro p hp
  have ok := ha.ok p hp
  cases p with
  | old x =>
    have hs : S x := ok
    simp only [change, lam_left right k r hs (ha.external h hp)]
  | probe i x y z =>
    simp only [Allowed] at ok
    have nx : old x ∉ b := fun hx => hb.external h.flip hx ok.1
    have ny : old y ∉ b := fun hy => hb.external h.flip hy ok.2.1
    simp [change, nx, ny]

theorem Patch.changes_right (h : Patch d S T E G u v)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (left : Tight d k r u v) (l : R) (s : Rows R V) (c : List (Point V R)) :
    total (change d (k + l - d u v) (amalgamate S T u v r s) (c ++ (a ++ b))) b =
      total (change d l s (c ++ b)) b := by
  apply total_congr
  intro p hp
  have ok := hb.ok p hp
  cases p with
  | old x =>
    have ht : T x := ok
    simp only [change, lam_right left l s ht (hb.external h.flip hp)]
  | probe i x y z =>
    simp only [Allowed] at ok
    have nx : old x ∉ a := fun hx => ha.external h hx ok.1
    have ny : old y ∉ a := fun hy => ha.external h hy ok.2.1
    simp [change, nx, ny]

def offset (L : R) (i j : Bool) := L - (if i then L else 0) - (if j then L else 0)

omit [LE R] in
theorem Patch.changes_poles (h : Patch d S T E G u v)
    (k l : R) (r s : Rows R V) (a b : List (Point V R)) (i j : Bool) :
    total (change d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ (a ++ b)))
        (poles u v i j) =
      total (change d k r (poles u v i j ++ a)) (poles u v i j) +
      total (change d l s (poles u v i j ++ b)) (poles u v i j) + offset (d u v) i j - d u v := by
  have hu := lam_common S T u v r s k l (d u v) h.left.first h.right.first
  have hv := lam_common S T u v r s k l (d u v) h.left.second h.right.second
  cases i <;> cases j <;> simp [offset, poles, flag, total, change, hu, hv] <;> grind only

/-- The full join identity for arbitrary probes, whose positions and
test membership play no role in the choice of rows. -/
theorem Patch.join_score (h : Patch d S T E G u v)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (left : Tight d k r u v) (right : Tight d l s u v) (i j : Bool) :
    score d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ (a ++ b)) =
      score d k r (poles u v i j ++ a) + score d l s (poles u v i j ++ b) +
      offset (d u v) i j + bonus r u v (poles u v i j ++ a) b +
      bonus s u v (poles u v i j ++ b) a := by
  unfold score
  rw [h.merge_hits ha hb, total_append, total_append, h.changes_left ha hb right,
    h.changes_right ha hb left, h.changes_poles]
  rw [total_append, total_append]
  grind only

omit [LE R] in
theorem empty_side (t : Tight d k r u v) (a : List (Point V R)) (i j : Bool)
    (ne : poles u v i j ++ a ≠ []) :
    score d k r (poles u v i j) + offset (d u v) i j + bonus r u v (poles u v i j) a = 0 := by
  unfold Tight at t
  have he : ∀ i j, i = true ∨ j = true →
      bonus r u v (poles u v i j) a = 0 := by
    intro i j ij
    have ho : old u ∈ poles (R := R) u v i j ∨ old v ∈ poles (R := R) u v i j := by
      simp only [mem_poles]
      grind only
    simp [bonus, unhit_end r u v _ ho]
  cases i <;> cases j
  · have na : a ≠ [] := ne
    simp [poles, flag, bonus, offset, na, score_empty, unhit_empty]
    grind only
  · rw [he _ _ (.inr rfl)]
    simp [poles, flag, offset, score_one]
    grind only
  · rw [he _ _ (.inl rfl)]
    simp [poles, flag, offset, score_one]
    grind only
  · rw [he _ _ (.inl rfl)]
    simp [poles, flag, offset, score_pair]
    grind only

theorem Patch.restrict_left (h : Patch d S T E G u v) (ha : Private d S E u v a)
    (left : Tight d k r u v) (right : Tight d l s u v) (i j : Bool)
    (ne : poles u v i j ++ a ≠ []) :
    score d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ a) =
      score d k r (poles u v i j ++ a) := by
  have empty : Private d T G u v [] := ⟨by simp, by simp, by simp, by simp⟩
  have eq := h.join_score ha empty left right i j
  have e := empty_side right a i j ne
  have z : bonus r u v (poles u v i j ++ a) [] = 0 := if_pos rfl
  rw [List.append_nil, List.append_nil, z] at eq
  grind only

theorem Patch.restrict_right (h : Patch d S T E G u v) (hb : Private d T G u v b)
    (left : Tight d k r u v) (right : Tight d l s u v) (i j : Bool)
    (ne : poles u v i j ++ b ≠ []) :
    score d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ b) =
      score d l s (poles u v i j ++ b) := by
  have empty : Private d S E u v [] := ⟨by simp, by simp, by simp, by simp⟩
  have eq := h.join_score empty hb left right i j
  have e := empty_side left b i j ne
  have z : bonus s u v (poles u v i j ++ b) [] = 0 := if_pos rfl
  rw [List.nil_append, List.append_nil, z] at eq
  grind only

end
end K33e.Protection
