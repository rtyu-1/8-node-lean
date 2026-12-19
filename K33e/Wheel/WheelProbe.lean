import K33e.Weights.Joint

/-! Universal probe criterion. Keeping all old vertices and at most two
specified probes suffices. There is no bound on the number of probes,
and their positions are arbitrary elements of the ordered ring. -/
namespace K33e.Protection

open Lean.Grind Std Point
noncomputable section
open Classical

variable {R V : Type} [CommRing R]

def base (k : R) (r : Rows R V) (xs : List V) (p : (V → Prop) → Prop) :=
  mass r (fun H => (∃ x ∈ xs, H x) ∨ p H) - k - total (lam k r) xs

def fee (d : V → V → R) (xs : List V) (u v : V) :=
  if u ∈ xs then 0 else d u v

def keepOld : List (Point V R) → List V
  | [] => []
  | old x :: t => x :: keepOld t
  | probe .. :: t => keepOld t

variable {d : V → V → R} {k : R} {r : Rows R V} {t : List (Point V R)}
  {S : V → Prop} {E : V → V → Prop}

omit [CommRing R] in
theorem keepOld_mem {x : V} : x ∈ keepOld t ↔ old x ∈ t := by
  induction t with
  | nil => simp [keepOld]
  | cons p t ih => cases p <;> simp [keepOld, ih]

omit [CommRing R] in
theorem keepOld_nd (h : t.Nodup) : (keepOld t).Nodup := by
  induction t with
  | nil => simp [keepOld]
  | cons p t ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp h
    cases p <;> simp [keepOld, keepOld_mem, hp, ih ht]

theorem change_cons (d : V → V → R) (k : R) (r : Rows R V) (t : List (Point V R))
    (i : Nat) (u v : V) (a : R) :
    change d k r (probe i u v a :: t) = change d k r t := by
  funext p
  cases p <;> simp [change]

private theorem neg_total (k : R) (r : Rows R V) (xs : List V) :
    total (fun x => -lam k r x) xs = -total (lam k r) xs := by
  induction xs <;> simp only [total] <;> grind only

omit [CommRing R] in
private theorem hit_old (xs : List V) (H : V → Prop) :
    hit (xs.map (old (R := R))) H ↔ ∃ x ∈ xs, H x := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨old x, List.mem_map_of_mem hx, h⟩

omit [CommRing R] in
private theorem hit_cons (i : Nat) (u v : V) (a : R) (t : List (Point V R)) (H : V → Prop) :
    hit (probe i u v a :: t) H ↔ hit t H ∨ H u ∧ H v := by
  simp [hit, sees]
  rw [or_comm]

theorem score_single (d : V → V → R) (k : R) (r : Rows R V)
    (i : Nat) (u v : V) (a : R) (xs : List V) :
    score d k r (probe i u v a :: xs.map old) =
    base k r xs (fun H => H u ∧ H v) +
      (if u ∈ xs then 0 else d u v - a) + (if v ∈ xs then 0 else a) := by
  have h : hit (probe i u v a :: xs.map old) =
      fun H => (∃ x ∈ xs, H x) ∨ H u ∧ H v := by
    funext H
    rw [hit_cons, hit_old]
  unfold score base
  rw [h, change_cons, total, total_map]
  simp [change, neg_total]
  grind only

theorem score_double (d : V → V → R) (k : R) (r : Rows R V)
    (i : Nat) (u v : V) (a : R) (j : Nat) (s z : V) (b : R) (xs : List V) :
    score d k r (probe i u v a :: probe j s z b :: xs.map old) =
    base k r xs (fun H => (H u ∧ H v) ∨ (H s ∧ H z)) +
      (if u ∈ xs then 0 else d u v - a) + (if v ∈ xs then 0 else a) +
      (if s ∈ xs then 0 else d s z - b) + (if z ∈ xs then 0 else b) := by
  have h : hit (probe i u v a :: probe j s z b :: xs.map old) =
      fun H => (∃ x ∈ xs, H x) ∨ (H u ∧ H v) ∨ (H s ∧ H z) := by
    funext H
    rw [hit_cons, hit_cons, hit_old]
    apply propext
    grind only
  unfold score base
  rw [h, change_cons, change_cons, total, total, total_map]
  simp [change, neg_total]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Simultaneous local tests, with union of common rows incorporating the
Q terms. The pair test includes the empty set and repeated edges. -/
structure Tests (d : V → V → R) (S : V → Prop) (E : V → V → Prop)
    (k : R) (r : Rows R V) : Prop where
  weights : ∀ h ∈ r, 0 ≤ h.1
  corrections : ∀ x, S x → 0 ≤ lam k r x
  tight : ∀ x y, E x y → Tight d k r x y
  diameter : ∀ xs : List V, xs.Nodup → (∀ x ∈ xs, S x) →
    ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ value k r xs
  single : ∀ xs : List V, xs.Nodup → (∀ x ∈ xs, S x) →
    ∀ u v, E u v → (u ∈ xs ↔ v ∈ xs) → ∀ x ∈ xs,
    d u v + d u x + d v x ≤ 2 * (base k r xs (fun H => H u ∧ H v) + fee d xs u v)
  pair : ∀ xs : List V, xs.Nodup → (∀ x ∈ xs, S x) →
    ∀ u v, E u v → (u ∈ xs ↔ v ∈ xs) → ∀ s z, E s z → (s ∈ xs ↔ z ∈ xs) →
    d u v + d s z + shorter (d u s + d v z) (d u z + d v s) ≤
      2 * (base k r xs (fun H => (H u ∧ H v) ∨ (H s ∧ H z)) + fee d xs u v + fee d xs s z)

theorem keepOld_le (w : ∀ h ∈ r, 0 ≤ h.1)
    (ok : ∀ p ∈ t, Allowed d S E p) (ps : List (Point V R)) :
    score d k r (ps ++ (keepOld t).map old) ≤ score d k r (ps ++ t) := by
  induction t generalizing ps with
  | nil => simp [keepOld]; grind only
  | cons p t ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp ok
    cases p with
    | old x =>
      have h := ih ht (ps ++ [old x])
      rw [List.append_assoc, List.append_assoc] at h
      exact h
    | probe i u v a =>
      have ha := add_probe d k r u v (ps ++ t) i a
      have hu := unhit_nonneg r u v (ps ++ t) w
      rw [← score_perm _ _ _ List.perm_middle] at ha
      specialize ih ht ps
      simp only [Allowed] at hp
      rw [keepOld]
      split at ha <;> split at ha <;> grind only

private theorem travel_end (m : Metric d) (i : Nat) (u v : V) (a : R) :
    travel d (probe i u v a) u ≤ a ∧ travel d (probe i u v a) v ≤ d u v - a := by
  have hu := shorter_le (a + d u u) (d u v - a + d v u)
  have hv := shorter_le (a + d u v) (d u v - a + d v v)
  rw [m.diag] at hu hv
  simp only [travel, m.diag]
  grind only

private theorem mixed {u v : V} (i : Nat) (a : R) (xs : List V)
    (h : ¬ (u ∈ xs ↔ v ∈ xs)) (hp : ∀ x, old x ∈ t ↔ x ∈ xs)
    (z : R) (hu : u ∈ xs → z ≤ a + score d k r t)
    (hv : v ∈ xs → z ≤ d u v - a + score d k r t) :
    z ≤ score d k r (probe i u v a :: t) := by
  have hh : old u ∈ t ∨ old v ∈ t := by rw [hp, hp]; grind only
  rw [add_probe, unhit_end r _ _ _ hh]
  simp only [hp]
  split <;> split <;> grind only

theorem Tests.single_probe (w : Tests d S E k r) (xs : List V)
    (nd : xs.Nodup) (ok : ∀ x ∈ xs, S x) (i : Nat) (u v : V) (a : R) (he : E u v)
    (x : V) (hx : x ∈ xs) :
    travel d (probe i u v a) x ≤ score d k r (probe i u v a :: xs.map old) := by
  have hh := shorter_le (a + d u x) (d u v - a + d v x)
  simp only [travel]
  by_cases h : u ∈ xs ↔ v ∈ xs
  · have h1 := w.single xs nd ok u v he h x hx
    rw [score_single]
    unfold fee at h1
    split at h1 <;> split <;> split <;> grind only
  apply mixed i a xs h (by simp)
  · intro hu
    rw [score_old]
    have := w.diameter xs nd ok u hu x hx
    grind only
  · intro hv
    rw [score_old]
    have := w.diameter xs nd ok v hv x hx
    grind only

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem fees {xs : List V} {u v : V} (d : V → V → R) (a : R)
    (h : u ∈ xs ↔ v ∈ xs) :
    (if u ∈ xs then 0 else d u v - a) + (if v ∈ xs then 0 else a) = fee d xs u v := by
  unfold fee
  split <;> split <;> grind only

private theorem pair_average (m : Metric d) (i : Nat) (u v : V) (a : R)
    (j : Nat) (s z : V) (b : R) (y : R)
    (h : d u v + d s z + shorter (d u s + d v z) (d u z + d v s) ≤ 2 * y) :
    dist d (probe i u v a) (probe j s z b) ≤ y := by
  have hu := shorter_le (a + travel d (probe j s z b) u)
    (d u v - a + travel d (probe j s z b) v)
  have hs := shorter_le (b + d s u) (d s z - b + d z u)
  have hz := shorter_le (b + d s v) (d s z - b + d z v)
  have hh := shorter_cases (d u s + d v z) (d u z + d v s)
  rw [m.sym u s, m.sym v z, m.sym u z, m.sym v s] at hh h
  simp only [dist, travel] at hu ⊢
  grind only

theorem Tests.double (w : Tests d S E k r) (m : Metric d) (xs : List V)
    (nd : xs.Nodup) (ok : ∀ x ∈ xs, S x) (i : Nat) (u v : V) (a : R) (he : E u v)
    (j : Nat) (s z : V) (b : R) (hf : E s z) :
    dist d (probe i u v a) (probe j s z b) ≤
      score d k r (probe i u v a :: probe j s z b :: xs.map old) := by
  by_cases h : u ∈ xs ↔ v ∈ xs
  · by_cases g : s ∈ xs ↔ z ∈ xs
    · apply pair_average m
      rw [score_double]
      have h1 := fees d a h
      have h2 := fees d b g
      have h3 := w.pair xs nd ok u v he h s z hf g
      grind only
    rw [score_perm _ _ _ (List.Perm.swap _ _ _)]
    apply mixed j b xs g (by simp)
    · intro hs
      have h1 := w.single_probe xs nd ok i u v a he s hs
      have h2 := dist_via m (probe i u v a) (probe j s z b) s
      have h3 := (travel_end m j s z b).1
      grind only
    · intro hz
      have h1 := w.single_probe xs nd ok i u v a he z hz
      have h2 := dist_via m (probe i u v a) (probe j s z b) z
      have h3 := (travel_end m j s z b).2
      grind only
  apply mixed i a xs h (by simp)
  · intro hu
    have h1 := w.single_probe xs nd ok j s z b hf u hu
    have h2 := dist_via m (probe i u v a) (probe j s z b) u
    have h3 := (travel_end m i u v a).1
    grind only
  · intro hv
    have h1 := w.single_probe xs nd ok j s z b hf v hv
    have h2 := dist_via m (probe i u v a) (probe j s z b) v
    have h3 := (travel_end m i u v a).2
    grind only

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem old_vertices (ok : ∀ p ∈ t, Allowed d S E p) :
    ∀ x ∈ keepOld t, S x := fun _ hx => ok _ (keepOld_mem.mp hx)

theorem Tests.pair_score (w : Tests d S E k r) (m : Metric d)
    (nd : t.Nodup) (ok : ∀ p ∈ t, Allowed d S E p)
    (p : Point V R) (hp : p ∈ t) (q : Point V R) (hq : q ∈ t) (hne : p ≠ q) :
    dist d p q ≤ score d k r t := by
  have p1 := List.perm_cons_erase hp
  have hq' : q ∈ t.erase p := (List.mem_cons.mp (p1.mem_iff.mp hq)).resolve_left (Ne.symm hne)
  let rest := (t.erase p).erase q
  have perm : t.Perm (p :: q :: rest) :=
    p1.trans (List.Perm.cons _ (List.perm_cons_erase hq'))
  have sub : ∀ x ∈ rest, Allowed d S E x := by
    intro x hx
    exact ok x (perm.mem_iff.mpr (by simp [hx]))
  have ho := old_vertices sub
  have ho' := keepOld_nd (perm.nodup nd)
  have hp' := ok _ hp
  have hq'' := ok _ hq
  rw [score_perm _ _ _ perm]
  have bound : dist d p q ≤ score d k r (p :: q :: (keepOld rest).map old) := by
    cases p with
    | old x =>
      cases q with
      | old y =>
        change d y x ≤ score d k r ((x :: y :: keepOld rest).map old)
        rw [score_old]
        exact w.diameter (x :: y :: keepOld rest) ho' (List.forall_mem_cons.mpr ⟨hp',
          List.forall_mem_cons.mpr ⟨hq'', ho⟩⟩) y (by simp) x (by simp)
      | probe j s z b =>
        rw [score_perm _ _ _ (List.Perm.swap _ _ _)]
        exact w.single_probe (x :: keepOld rest) ho'
          (List.forall_mem_cons.mpr ⟨hp', ho⟩) j s z b hq''.2.2.1 x (by simp)
    | probe i u v a =>
      cases q with
      | old y =>
        simp only [dist, travel, m.sym y u, m.sym y v]
        exact w.single_probe (y :: keepOld rest) ho'
          (List.forall_mem_cons.mpr ⟨hq'', ho⟩) i u v a hp'.2.2.1 y (by simp)
      | probe j s z b =>
        exact w.double m _ ho' ho i u v a hp'.2.2.1 j s z b hq''.2.2.1
  have mono : score d k r (p :: q :: (keepOld rest).map old) ≤
      score d k r (p :: q :: rest) := keepOld_le w.weights sub [p,q]
  grind only

private theorem dist_nonneg' (m : Metric d) {p q : Point V R}
    (hp : Allowed d S E p) (hq : Allowed d S E q) : 0 ≤ dist d p q := by
  cases p with
  | old x => exact travel_nonneg m hq x
  | probe i u v a =>
    have h1 := travel_nonneg m hq u
    have h2 := travel_nonneg m hq v
    have h3 := shorter_cases (a + travel d q u) (d u v - a + travel d q v)
    simp only [Allowed] at hp
    simp only [dist]
    grind only

theorem Tests.joint (w : Tests d S E k r) (m : Metric d) : Joint d S E k r := by
  refine ⟨w.weights, w.corrections, w.tight, ?_⟩
  intro t nd ok
  refine ⟨?_, w.pair_score m nd ok⟩
  intro ne
  cases t with
  | nil => exact False.elim (ne rfl)
  | cons p t =>
    have hp := ok p (by simp)
    cases t with
    | nil =>
      cases p with
      | old x => rw [score_one]; grind only
      | probe i u v a =>
        have ht := w.tight u v hp.2.2.1
        unfold Tight at ht
        rw [add_probe, score_empty, unhit_empty]
        simp
        grind only
    | cons q qs =>
      have hq := ok q (by simp)
      have hne : p ≠ q := by
        intro heq
        exact (List.nodup_cons.mp nd).1 (by simp [heq])
      have h1 := w.pair_score m nd ok p (by simp) q (by simp) hne
      have h2 := dist_nonneg' m hp hq
      grind only

end
end K33e.Protection
