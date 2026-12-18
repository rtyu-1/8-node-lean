import Std

/-! Geometry of the metric representatives. The input is the upper triangle of a
semimetric in lexicographic order. All tests refer to that same semimetric. -/

namespace NCC41

structure Metric where
  n : Nat
  dist : Nat → Nat → Nat
  edges : Array (Nat × Nat)
  demands : Array (Nat × Nat)

namespace Metric

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter (u < ·)).map (u, ·)

private def readDist (n : Nat) (ds : Array Nat) (x y : Nat) : Nat :=
  let u := min x y
  let v := max x y
  if x == y then 0 else ds.getD (u * (2 * n - u - 1) / 2 + (v - u - 1)) 0

private def edgeTest (n : Nat) (d : Nat → Nat → Nat) (p : Nat × Nat) : Bool :=
  (List.range n).all fun w =>
    w == p.1 || w == p.2 || decide (d p.1 p.2 < d p.1 w + d w p.2)

private def demandTest (n : Nat) (d : Nat → Nat → Nat) (p : Nat × Nat) : Bool :=
  decide (0 < d p.1 p.2) && (List.range n).all fun w =>
    w == p.1 || w == p.2 ||
    (decide (d p.1 w < d p.1 p.2 + d p.2 w) &&
     decide (d p.2 w < d p.1 p.2 + d p.1 w))

def values (m : Metric) : List Nat :=
  (pairs m.n).map fun p => m.dist p.1 p.2

private def lawTest (m : Metric) : Bool :=
  (List.range m.n).all fun u => m.dist u u == 0 &&
    (List.range m.n).all fun v => m.dist u v == m.dist v u &&
      (List.range m.n).all fun w => decide (m.dist u v ≤ m.dist u w + m.dist w v)

/-- The round trip check ties each distance back to its exact place in the input. -/
def make (n : Nat) (ds : Array Nat) : Except String Metric :=
  let d := readDist n ds
  let m : Metric := ⟨n, d, ((pairs n).filter (edgeTest n d)).toArray,
    ((pairs n).filter (demandTest n d)).toArray⟩
  if m.values != ds.toList then .error "wrong distance vector"
  else if ds.foldl Nat.gcd 0 != 1 then .error "nonprimitive distance vector"
  else if !lawTest m then .error "semimetric laws failed"
  else .ok m

def price (m : Metric) : Nat := m.values.min?.getD 0

private def mergeTest (m : Metric) : Bool :=
  (pairs m.n).any fun p =>
    (List.range m.n).all fun w =>
      w == p.1 || w == p.2 || m.dist p.1 w == m.dist p.2 w

private def twoHopTest (m : Metric) : Bool :=
  let a := m.price
  decide (0 < a) &&
    (m.edges.toList.all fun p => m.dist p.1 p.2 == a) &&
    (m.demands.toList.all fun p => m.dist p.1 p.2 == 2 * a)

def route (m : Metric) : String :=
  if mergeTest m then "merge" else if twoHopTest m then "twohop" else "entropy"

private def autTest (m : Metric) (p : Array Nat) : Bool :=
  p.toList.mergeSort == List.range m.n && (List.range m.n).all fun u =>
    (List.range m.n).all fun v =>
      m.dist (p.getD u 0) (p.getD v 0) == m.dist u v

/-- Extend each distance-preserving injection one vertex at a time. -/
def aut (m : Metric) : Array (Array Nat) :=
  let candidates := (List.range m.n).foldl (fun (ps : Array (Array Nat)) u =>
    ps.flatMap fun p =>
      ((Array.range m.n).filter fun v =>
        !p.contains v && (List.range u).all fun i =>
          m.dist u i == m.dist v (p.getD i 0)).map (p.push ·)) #[#[]]
  candidates.filter (autTest m)

/-! Reflection of the finite tests. -/

theorem mem_pairs {n u v : Nat} : (u, v) ∈ pairs n ↔ u < v ∧ v < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, ⟨hv, h⟩, rfl, rfl⟩
    exact ⟨h, hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨u, Nat.lt_trans h hv, v, ⟨hv, h⟩, rfl, rfl⟩

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  rw [List.nodup_iff_pairwise_ne, pairs, List.pairwise_flatMap]
  constructor
  · intro u _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => h (Prod.mk.inj eq).2)
      (List.filter_sublist.nodup List.nodup_range)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b ne x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1

/-- Semimetric and the two sets in (2) and (3), with no repeated coordinates. -/
structure Valid (m : Metric) : Prop where
  diag : ∀ u, u < m.n → m.dist u u = 0
  symm : ∀ u, u < m.n → ∀ v, v < m.n → m.dist u v = m.dist v u
  triangle : ∀ u, u < m.n → ∀ v, v < m.n → ∀ w, w < m.n →
    m.dist u v ≤ m.dist u w + m.dist w v
  edges_iff : ∀ u v, (u,v) ∈ m.edges ↔ u < v ∧ v < m.n ∧
    ∀ w, w < m.n → w ≠ u → w ≠ v → m.dist u v < m.dist u w + m.dist w v
  demands_iff : ∀ u v, (u,v) ∈ m.demands ↔ u < v ∧ v < m.n ∧
    0 < m.dist u v ∧ ∀ w, w < m.n → w ≠ u → w ≠ v →
      m.dist u w < m.dist u v + m.dist v w ∧ m.dist v w < m.dist u v + m.dist u w
  edges_nodup : m.edges.toList.Nodup
  demands_nodup : m.demands.toList.Nodup

private theorem except_ends {P : Prop} {x u v : Nat} :
    ((x = u ∨ x = v) ∨ P) ↔ (x ≠ u → x ≠ v → P) := by
  grind

private theorem build_valid {n : Nat} {d : Nat → Nat → Nat}
    (e : Array (Nat × Nat)) (r : Array (Nat × Nat))
    (he : e = ((pairs n).filter (edgeTest n d)).toArray)
    (hr : r = ((pairs n).filter (demandTest n d)).toArray)
    (h : lawTest ⟨n, d, e, r⟩ = true) : Valid ⟨n, d, e, r⟩ := by
  simp only [lawTest, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨fun u hu => (h u hu).1, fun u hu v hv => ((h u hu).2 v hv).1,
    fun u hu v hv => ((h u hu).2 v hv).2, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [he, List.mem_toArray, List.mem_filter, mem_pairs, edgeTest,
      List.all_eq_true, List.mem_range, Bool.or_eq_true_iff, beq_iff_eq, decide_eq_true_eq,
      except_ends, and_assoc]
  · intro u v
    simp only [hr, List.mem_toArray, List.mem_filter, mem_pairs, demandTest,
      List.all_eq_true, List.mem_range, Bool.or_eq_true_iff, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, except_ends, and_assoc]
  · simp only [he, List.toList_toArray]
    exact List.filter_sublist.nodup (pairs_nodup n)
  · simp only [hr, List.toList_toArray]
    exact List.filter_sublist.nodup (pairs_nodup n)

theorem make_spec {n : Nat} {ds : Array Nat} {m : Metric} (h : make n ds = .ok m) :
    m.n = n ∧ m.values = ds.toList ∧ ds.foldl Nat.gcd 0 = 1 ∧ m.Valid := by
  unfold make at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  next hvalues =>
    split at h <;> first | contradiction | skip
    next hgcd =>
      split at h <;> first | contradiction | skip
      next hlaw =>
        cases h
        refine ⟨rfl, ?_, ?_, build_valid _ _ rfl rfl ?_⟩
        · simpa using hvalues
        · simpa using hgcd
        · simpa using hlaw

theorem make_sound {n : Nat} {ds : Array Nat} {m : Metric} (h : make n ds = .ok m) :
    m.n = n ∧ m.Valid := ⟨(make_spec h).1, (make_spec h).2.2.2⟩

def Mergeable (m : Metric) : Prop :=
  ∃ u v, u < v ∧ v < m.n ∧
    ∀ w, w < m.n → w ≠ u → w ≠ v → m.dist u w = m.dist v w

def TwoHop (m : Metric) : Prop :=
  0 < m.price ∧
    (∀ p ∈ m.edges, m.dist p.1 p.2 = m.price) ∧
    (∀ p ∈ m.demands, m.dist p.1 p.2 = 2 * m.price)

private theorem mergeTest_iff (m : Metric) : mergeTest m = true ↔ m.Mergeable := by
  simp only [mergeTest, Mergeable, List.any_eq_true, Prod.exists, mem_pairs, List.all_eq_true,
    List.mem_range, Bool.or_eq_true_iff, beq_iff_eq, except_ends, and_assoc]

private theorem twoHopTest_iff (m : Metric) : twoHopTest m = true ↔ m.TwoHop := by
  simp only [twoHopTest, TwoHop, Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff,
    beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem route_merge (m : Metric) : m.route = "merge" ↔ m.Mergeable := by
  rw [route, ← mergeTest_iff]
  cases mergeTest m <;> cases twoHopTest m <;> decide

theorem route_twohop (m : Metric) : m.route = "twohop" ↔ ¬m.Mergeable ∧ m.TwoHop := by
  rw [route, ← mergeTest_iff, ← twoHopTest_iff]
  cases mergeTest m <;> cases twoHopTest m <;> decide

theorem route_entropy (m : Metric) : m.route = "entropy" ↔ ¬m.Mergeable ∧ ¬m.TwoHop := by
  rw [route, ← mergeTest_iff, ← twoHopTest_iff]
  cases mergeTest m <;> cases twoHopTest m <;> decide

theorem aut_sound {m : Metric} {p : Array Nat} (h : p ∈ m.aut) :
    p.toList.Perm (List.range m.n) ∧ ∀ u, u < m.n → ∀ v, v < m.n →
      m.dist (p.getD u 0) (p.getD v 0) = m.dist u v := by
  have hp := (Array.mem_filter.mp h).2
  simp only [autTest, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  exact ⟨(List.mergeSort_perm _ _).symm.trans (List.Perm.of_eq hp.1), hp.2⟩

/-! A zero distance forces the merge test. The other two branches therefore
have positive distances and allow both metric reductions. -/

def Positive (m : Metric) : Prop :=
  ∀ u, u < m.n → ∀ v, v < m.n → u ≠ v → 0 < m.dist u v

theorem Valid.positive {m : Metric} (h : m.Valid) (hn : ¬m.Mergeable) : m.Positive := by
  intro u hu v hv ne
  apply Classical.byContradiction
  intro hz
  have eq := h.symm u hu v hv
  have eqOutside : ∀ w, w < m.n → m.dist u w = m.dist v w := by
    intro w hw
    have := h.triangle u hu w hw v hv
    have := h.triangle v hv w hw u hu
    omega
  apply hn
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact ⟨u,v,lt,hv,fun w hw _ _ => eqOutside w hw⟩
  · exact ⟨v,u,gt,hu,fun w hw _ _ => (eqOutside w hw).symm⟩

theorem TwoHop.nonadjacent {m : Metric} (h : m.TwoHop)
    {p : Nat × Nat} (hp : p ∈ m.demands) : p ∉ m.edges := by
  intro he
  have := h.1
  have := h.2.1 p he
  have := h.2.2 p hp
  omega

/-- Either orientation of a pair in one of the two arrays. -/
def Link (ps : Array (Nat × Nat)) (u v : Nat) : Prop :=
  (u,v) ∈ ps ∨ (v,u) ∈ ps

/-- A walk of length t, composed only from retained edges. -/
inductive Walk (m : Metric) : Nat → Nat → Nat → Prop
  | refl (u) : u < m.n → Walk m u u 0
  | edge (u v) : u < m.n → v < m.n → Link m.edges u v → Walk m u v (m.dist u v)
  | join {u w v s t} : Walk m u w s → Walk m w v t → Walk m u v (s + t)

theorem Walk.lower {m : Metric} (h : m.Valid) {u v t} (p : Walk m u v t) :
    u < m.n ∧ v < m.n ∧ m.dist u v ≤ t := by
  induction p with
  | refl u hu => exact ⟨hu, hu, by rw [h.diag u hu]; exact Nat.le_refl _⟩
  | edge u v hu hv _ => exact ⟨hu, hv, Nat.le_refl _⟩
  | @join u w v s t _ _ h₁ h₂ =>
    exact ⟨h₁.1, h₂.2.1, Nat.le_trans (h.triangle u h₁.1 v h₂.2.1 w h₂.1)
      (Nat.add_le_add h₁.2.2 h₂.2.2)⟩

namespace Valid

variable {m : Metric} (h : m.Valid)

include h

private theorem splitEdge (u v : Nat) (hu : u < m.n) (hv : v < m.n)
    (ne : u ≠ v) (he : ¬Link m.edges u v) :
    ∃ w, w < m.n ∧ w ≠ u ∧ w ≠ v ∧ m.dist u v = m.dist u w + m.dist w v := by
  have hd : ¬∀ w, w < m.n → w ≠ u → w ≠ v →
      m.dist u v < m.dist u w + m.dist w v := by
    intro hall
    apply he
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl ((h.edges_iff u v).mpr ⟨lt,hv,hall⟩)
    · refine Or.inr ((h.edges_iff v u).mpr ⟨gt,hu,?_⟩)
      intro w hw nwv nwu
      rw [h.symm v hv u hu, h.symm v hv w hw, h.symm w hw u hu, Nat.add_comm]
      exact hall w hw nwu nwv
  simp only [Classical.not_forall, Nat.not_lt] at hd
  obtain ⟨w, hw, hwu, hwv, hl⟩ := hd
  exact ⟨w, hw, hwu, hwv, Nat.le_antisymm (h.triangle u hu v hv w hw) hl⟩

/-- Retained edges realize all distances. Together with Walk.lower this gives
the shortest-path property, without running a shortest-path oracle. -/
theorem realizes (pos : m.Positive) (u v : Nat) (hu : u < m.n) (hv : v < m.n) :
    Walk m u v (m.dist u v) := by
  suffices ∀ k, m.dist u v < k → Walk m u v (m.dist u v) from
    this _ (Nat.lt_succ_self _)
  intro k
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    intro hk
    by_cases eq : u = v
    · subst v
      rw [h.diag u hu]
      exact Walk.refl _ hu
    by_cases he : Link m.edges u v
    · exact Walk.edge _ _ hu hv he
    obtain ⟨w, hw, hwu, hwv, heq⟩ := h.splitEdge u v hu hv eq he
    have := pos u hu w hw (Ne.symm hwu)
    have := pos w hw v hv hwv
    rw [heq]
    exact Walk.join (ih u w hu hw (by omega)) (ih w v hw hv (by omega))

private theorem distBound {u v} (hu : u < m.n) (hv : v < m.n) (ne : u ≠ v) :
    m.dist u v ≤ m.values.max?.getD 0 := by
  have hm : m.dist u v ∈ m.values := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact List.mem_map.mpr ⟨(u,v), mem_pairs.mpr ⟨lt,hv⟩, rfl⟩
    · exact List.mem_map.mpr ⟨(v,u), mem_pairs.mpr ⟨gt,hu⟩, h.symm v hv u hu⟩
  cases hs : m.values.max? with
  | none => rw [List.max?_eq_none_iff.mp hs] at hm; contradiction
  | some a => exact (List.max?_eq_some_iff.mp hs).2 _ hm

private theorem extendOne (pos : m.Positive) (u v : Nat) (hu : u < m.n)
    (hv : v < m.n) (ne : u ≠ v) (hn : ¬Link m.demands u v) :
    ∃ w, w < m.n ∧ w ≠ u ∧ w ≠ v ∧
      (m.dist u w = m.dist u v + m.dist v w ∨
       m.dist w v = m.dist w u + m.dist u v) := by
  have hd : ¬∀ w, w < m.n → w ≠ u → w ≠ v →
      m.dist u w < m.dist u v + m.dist v w ∧ m.dist v w < m.dist u v + m.dist u w := by
    intro hall
    apply hn
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl ((h.demands_iff u v).mpr ⟨lt,hv,pos u hu v hv ne,hall⟩)
    · refine Or.inr ((h.demands_iff v u).mpr ⟨gt,hu,pos v hv u hu (Ne.symm ne),?_⟩)
      intro w hw nwv nwu
      rw [h.symm v hv u hu]
      exact (hall w hw nwu nwv).symm
  simp only [Classical.not_forall] at hd
  obtain ⟨w, hw, hwu, hwv, hl⟩ := hd
  refine ⟨w, hw, hwu, hwv, ?_⟩
  have := h.triangle u hu w hw v hv
  have := h.triangle w hw v hv u hu
  have := h.symm w hw u hu
  have := h.symm w hw v hv
  omega

/-- For every ordered pair of distinct vertices a maximal demand exists in
the correct orientation. This proves the geometry used in session dominance. -/
theorem extendsToDemand (pos : m.Positive) (u v : Nat) (hu : u < m.n) (hv : v < m.n)
    (ne : u ≠ v) : ∃ a b, a < m.n ∧ b < m.n ∧ Link m.demands a b ∧
      m.dist a b = m.dist a u + m.dist u v + m.dist v b := by
  let top := m.values.max?.getD 0
  suffices ∀ k, top < m.dist u v + k →
      ∃ a b, a < m.n ∧ b < m.n ∧ Link m.demands a b ∧
        m.dist a b = m.dist a u + m.dist u v + m.dist v b from
    this (top + 1) (by omega)
  intro k
  induction k generalizing u v with
  | zero =>
    have hl : m.dist u v ≤ top := h.distBound hu hv ne
    omega
  | succ k ih =>
    intro hk
    by_cases hd : Link m.demands u v
    · exact ⟨u,v,hu,hv,hd,by rw [h.diag u hu, h.diag v hv, Nat.zero_add, Nat.add_zero]⟩
    obtain ⟨w, hw, hwu, hwv, heq⟩ := h.extendOne pos u v hu hv ne hd
    rcases heq with heq | heq
    · have := pos v hv w hw (Ne.symm hwv)
      obtain ⟨a,b,ha,hb,hab,hdist⟩ := ih u w hu hw (Ne.symm hwu) (by omega)
      have := h.triangle v hv b hb w hw
      have := h.triangle a ha b hb v hv
      have := h.triangle a ha v hv u hu
      exact ⟨a,b,ha,hb,hab,by omega⟩
    · have := pos w hw u hu hwu
      obtain ⟨a,b,ha,hb,hab,hdist⟩ := ih w v hw hv hwv (by omega)
      have := h.triangle a ha u hu w hw
      have := h.triangle a ha b hb u hu
      have := h.triangle u hu b hb v hv
      exact ⟨a,b,ha,hb,hab,by omega⟩

end Valid

/-! Symmetry. The executable search finds every isometry, and all its
images are legitimate vertices and pairs in the pricing model. -/

private theorem getD_at {p : Array Nat} {i : Nat} (hi : i < p.size) :
    p.getD i 0 = p[i] := by
  simp [hi]

private theorem permutation_ne {n : Nat} {p : Array Nat} (hp : p.toList.Perm (List.range n))
    {i j : Nat} (hi : i < p.size) (hj : j < p.size) (lt : i < j) :
    p[i] ≠ p[j] := by
  have hd := hp.nodup_iff.mpr List.nodup_range
  have hne := List.pairwise_iff_getElem.mp hd i j (by simpa using hi) (by simpa using hj) lt
  simpa using hne

private theorem sorted_perm {n : Nat} {p : Array Nat} (hp : p.toList.Perm (List.range n)) :
    p.toList.mergeSort = List.range n := by
  apply List.Perm.eq_of_sorted (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    _ List.pairwise_le_range ((List.mergeSort_perm _ _).trans hp)
  exact (List.sorted_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp; omega) (by simp; omega) _).imp (fun h => of_decide_eq_true h)

theorem aut_complete {m : Metric} {p : Array Nat} (hp : p.toList.Perm (List.range m.n))
    (hd : ∀ u, u < m.n → ∀ v, v < m.n →
      m.dist (p.getD u 0) (p.getD v 0) = m.dist u v) : p ∈ m.aut := by
  have hn : p.size = m.n := by simpa using hp.length_eq
  let step := fun (ps : Array (Array Nat)) (u : Nat) =>
    ps.flatMap fun q =>
      ((Array.range m.n).filter fun v =>
        !q.contains v && (List.range u).all fun i =>
          m.dist u i == m.dist v (q.getD i 0)).map (q.push ·)
  have all : ∀ k, k ≤ m.n → p.extract 0 k ∈ (List.range k).foldl step #[#[]] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hks : k < p.size := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine Array.mem_flatMap.mpr ⟨p.extract 0 k, ih (by omega), ?_⟩
      refine Array.mem_map.mpr ⟨p[k], Array.mem_filter.mpr ⟨?_, ?_⟩,
        (Array.extract_succ_right (by omega) hks).symm⟩
      · exact Array.mem_range.mpr (List.mem_range.mp (hp.mem_iff.mp
          (Array.mem_toList_iff.mpr (Array.getElem_mem _))))
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
          beq_iff_eq]
        constructor
        · rw [← Bool.not_eq_true]
          intro hmem
          obtain ⟨j,hj,he⟩ := Array.mem_iff_getElem.mp (Array.contains_iff_mem.mp hmem)
          have hjk : j < k := by simp only [Array.size_extract] at hj; omega
          simp only [Array.getElem_extract, Nat.zero_add] at he
          exact permutation_ne hp (by omega) hks hjk he
        · intro i hi
          have hi' : i < (p.extract 0 k).size := by rw [Array.size_extract]; omega
          simp only [getD_at hi', Array.getElem_extract, Nat.zero_add]
          rw [← getD_at hks,
            ← getD_at (p := p) (i := i) (by omega)]
          exact (hd k (by omega) i (by omega)).symm
  refine Array.mem_filter.mpr ⟨?_,?_⟩
  · have h := all m.n (Nat.le_refl _)
    rw [← hn, Array.extract_size, hn] at h
    exact h
  · simp only [autTest, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨sorted_perm hp, hd⟩

theorem aut_bijective {m : Metric} {p : Array Nat} (hp : p ∈ m.aut) :
    (∀ i, i < m.n → p.getD i 0 < m.n) ∧
    (∀ i, i < m.n → ∀ j, j < m.n → i ≠ j → p.getD i 0 ≠ p.getD j 0) ∧
    ∀ w, w < m.n → ∃ i, i < m.n ∧ p.getD i 0 = w := by
  have perm := (aut_sound hp).1
  have hn : p.size = m.n := by simpa using perm.length_eq
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < p.size := by omega
    rw [getD_at hi']
    exact List.mem_range.mp (perm.mem_iff.mp
      (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
  · intro i hi j hj ne
    have hi' : i < p.size := by omega
    have hj' : j < p.size := by omega
    rw [getD_at hi', getD_at hj']
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact permutation_ne perm hi' hj' lt
    · exact Ne.symm (permutation_ne perm hj' hi' gt)
  · intro w hw
    have hw' := Array.mem_toList_iff.mp (perm.mem_iff.mpr (List.mem_range.mpr hw))
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hw'
    exact ⟨i, by omega, getD_at hi⟩

/-- The two coordinates changed by relabeling are always present, including
when a permutation reverses the order of an unordered pair. -/
theorem Valid.aut_pairs {m : Metric} (h : m.Valid) {p : Array Nat} (hp : p ∈ m.aut)
    (u v : Nat) :
    let a := p.getD u 0
    let b := p.getD v 0
    ((u,v) ∈ m.edges → (min a b, max a b) ∈ m.edges) ∧
    ((u,v) ∈ m.demands → (min a b, max a b) ∈ m.demands) := by
  dsimp only
  let a := p.getD u 0
  let b := p.getD v 0
  obtain ⟨within,inj,surj⟩ := aut_bijective hp
  have d := (aut_sound hp).2
  rw [h.edges_iff, h.edges_iff, h.demands_iff, h.demands_iff]
  constructor
  · rintro ⟨lt,hv,short⟩
    have hu := Nat.lt_trans lt hv
    have ha : a < m.n := within _ hu
    have hb : b < m.n := within _ hv
    have ne : a ≠ b := inj u hu v hv (Nat.ne_of_lt lt)
    have sym := h.symm a ha b hb
    have cost : m.dist a b = m.dist u v := d u hu v hv
    refine ⟨by change min a b < max a b; omega, by change max a b < m.n; omega,?_⟩
    intro w hw nmin nmax
    change w ≠ min a b at nmin
    change w ≠ max a b at nmax
    obtain ⟨i, hi, eq⟩ := surj w hw
    have nwu : w ≠ a := by omega
    have nwv : w ≠ b := by omega
    have hiu : i ≠ u := by rintro rfl; exact nwu eq.symm
    have hiv : i ≠ v := by rintro rfl; exact nwv eq.symm
    have hinge : m.dist a b < m.dist a w + m.dist w b := by
      rw [← eq, cost, show m.dist a (p.getD i 0) = _ from d u hu i hi,
        show m.dist (p.getD i 0) b = _ from d i hi v hv]
      exact short i hi hiu hiv
    change m.dist (min a b) (max a b) < m.dist (min a b) w + m.dist w (max a b)
    rcases Nat.lt_or_gt_of_ne ne with low|high
    · rwa [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),
        ← sym,h.symm b hb w hw,h.symm w hw a ha,Nat.add_comm]
      exact hinge
  · rintro ⟨lt,hv,pos,maximal⟩
    have hu := Nat.lt_trans lt hv
    have ha : a < m.n := within _ hu
    have hb : b < m.n := within _ hv
    have ne : a ≠ b := inj u hu v hv (Nat.ne_of_lt lt)
    have sym := h.symm a ha b hb
    have cost : m.dist a b = m.dist u v := d u hu v hv
    refine ⟨by change min a b < max a b; omega, by change max a b < m.n; omega, ?_, ?_⟩
    · change 0 < m.dist (min a b) (max a b)
      rcases Nat.lt_or_gt_of_ne ne with low|high
      · rwa [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega),cost]
      · rwa [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),← sym,cost]
    intro w hw nmin nmax
    change w ≠ min a b at nmin
    change w ≠ max a b at nmax
    obtain ⟨i, hi, eq⟩ := surj w hw
    have nwu : w ≠ a := by omega
    have nwv : w ≠ b := by omega
    have hiu : i ≠ u := by rintro rfl; exact nwu eq.symm
    have hiv : i ≠ v := by rintro rfl; exact nwv eq.symm
    have block : m.dist a w < m.dist a b + m.dist b w ∧
        m.dist b w < m.dist a b + m.dist a w := by
      rw [← eq, cost, show m.dist a (p.getD i 0) = _ from d u hu i hi,
        show m.dist b (p.getD i 0) = _ from d v hv i hi]
      exact maximal i hi hiu hiv
    change m.dist (min a b) w < m.dist (min a b) (max a b) + m.dist (max a b) w ∧
      m.dist (max a b) w < m.dist (min a b) (max a b) + m.dist (min a b) w
    rcases Nat.lt_or_gt_of_ne ne with low|high
    · rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
      exact block
    · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),← sym]
      exact block.symm

end Metric
end NCC41
