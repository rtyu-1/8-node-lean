import K33e.Weights.Protection

/-! Joint protection, including tests with previously added probes.
The lower and upper protection bounds are obtained by adding one more
probe at the position where the two routes to a chosen point agree. -/
namespace K33e.Protection
open Lean.Grind Std Point
noncomputable section
open Classical

variable {V R : Type} {S T : V → Prop} {E G : V → V → Prop} {u v : V}
  {d : V → V → R} {k l : R} {r s : Rows R V} {a b : List (Point V R)}

def flag (x : V) (i : Bool) : List (Point V R) := if i then [old x] else []
def poles (u v : V) (i j : Bool) : List (Point V R) := flag u i ++ flag v j

theorem mem_poles {p : Point V R} {i j : Bool} :
    p ∈ poles u v i j ↔ (p = old u ∧ i = true) ∨ (p = old v ∧ j = true) := by
  cases i <;> cases j <;> simp [poles, flag]

def tag : Point V R → Nat
  | old _ => 0
  | probe i _ _ _ => i

theorem fresh (a : List (Point V R)) : ∃ i, ∀ p ∈ a, tag p < i := by
  induction a with
  | nil => exact ⟨0, by simp⟩
  | cons x a ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨tag x + i + 1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · omega
    · have := hi p h; omega

variable [CommRing R]

def unhit (r : Rows R V) (u v : V) (a : List (Point V R)) :=
  mass r (fun H => (H u ∧ H v) ∧ ¬hit a H)

theorem unhit_end (r : Rows R V) (u v : V) (a : List (Point V R))
    (h : old u ∈ a ∨ old v ∈ a) : unhit r u v a = 0 := by
  unfold unhit
  rw [← mass_false r]
  apply mass_congr
  intro H
  refine iff_false_intro ?_
  rintro ⟨⟨hu,hv⟩, no⟩
  rcases h with h|h
  · exact no ⟨old u, h, hu⟩
  · exact no ⟨old v, h, hv⟩

theorem unhit_empty (r : Rows R V) (u v : V) :
    unhit r u v [] = mass r (fun H => H u ∧ H v) := by simp [unhit, hit]

theorem add_probe (d : V → V → R) (k : R) (r : Rows R V) (u v : V)
    (a : List (Point V R)) (i : Nat) (z : R) :
    score d k r (probe i u v z :: a) =
      score d k r a + unhit r u v a +
      ((if old u ∈ a then 0 else d u v - z) + (if old v ∈ a then 0 else z)) := by
  have hits : hit (probe i u v z :: a) = fun H => hit a H ∨ (H u ∧ H v) := by
    funext H
    simp [hit, sees]
    rw [or_comm]
  have same : change d k r (probe i u v z :: a) = change d k r a := by
    funext p
    cases p <;> simp [change]
  unfold score unhit
  rw [hits, mass_union, same, total]
  simp only [change]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem unhit_nonneg (r : Rows R V) (u v : V) (a : List (Point V R))
    (pos : ∀ h ∈ r, 0 ≤ h.1) : 0 ≤ unhit r u v a := by
  unfold unhit mass
  induction r with
  | nil => rw [total]; grind only
  | cons h r ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp pos
    specialize ih ht
    rw [total]
    split <;> grind only

def Halves (R : Type) [CommRing R] := ∀ x : R, ∃ y, y + y = x

structure Seam (d : V → V → R) (S : V → Prop) (E : V → V → Prop) (u v : V) : Prop where
  first : S u
  second : S v
  edge : E u v
  ne : u ≠ v

structure Private (d : V → V → R) (S : V → Prop) (E : V → V → Prop) (u v : V)
    (a : List (Point V R)) : Prop where
  nd : a.Nodup
  ok : ∀ p ∈ a, Allowed d S E p
  left : old u ∉ a
  right : old v ∉ a

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Private.test (h : Private d S E u v a) (e : Seam d S E u v)
    (j : Joint d S E k r) (i b : Bool) : Pays d k r (poles u v i b ++ a) := by
  apply j.pays
  · have hu := h.left
    have hv := h.right
    have hn := h.nd
    have he := e.ne
    cases i <;> cases b <;> simp [poles, flag, hu, hv, hn, he]
  · intro p hp
    rcases List.mem_append.mp hp with p₀|p₀
    · rcases mem_poles.mp p₀ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact e.first
      · exact e.second
    · exact h.ok p p₀

/-- Equalize the two routes. Only division by two is needed in addition
to the ordered-ring laws. The target may itself be a probe. -/
theorem equalizer (m : Metric d) (half : Halves R) (p : Point V R) (u v : V) :
    ∃ z, 0 ≤ z ∧ z ≤ d u v ∧ ∀ i,
      2 * dist d (probe i u v z) p = d u v + travel d p u + travel d p v := by
  obtain ⟨z, hz⟩ := half (d u v - travel d p u + travel d p v)
  have h₁ := travel_tri m p u v
  have h₂ := travel_tri m p v u
  rw [m.sym v u] at h₁
  refine ⟨z, by grind only, by grind only, ?_⟩
  intro i
  change 2 * shorter (z + travel d p u) (d u v - z + travel d p v) = _
  have := shorter_cases (z + travel d p u) (d u v - z + travel d p v)
  grind only

theorem Joint.semiperimeter (j : Joint d S E k r) (m : Metric d) (half : Halves R)
    (e : Seam d S E u v) (nd : a.Nodup) (ok : ∀ p ∈ a, Allowed d S E p)
    {p} (hp : p ∈ a) (flags : old u ∈ a ↔ old v ∈ a) :
    d u v + travel d p u + travel d p v ≤
      2 * (score d k r a + unhit r u v a + (if old u ∈ a then 0 else d u v)) := by
  obtain ⟨z, hz, hL, he⟩ := equalizer m half p u v
  obtain ⟨i, hi⟩ := fresh a
  have hn : probe i u v z ∉ a := by
    intro ha
    have hh : i < i := hi _ ha
    omega
  have pay := j.pays (probe i u v z :: a) (List.nodup_cons.mpr ⟨hn, nd⟩)
    (List.forall_mem_cons.mpr ⟨⟨e.first, e.second, e.edge, e.ne, hz, hL⟩, ok⟩)
  have h := pay.2 _ (.head _) p (.tail _ hp) (fun eq => hn (eq.symm ▸ hp))
  rw [add_probe] at h
  rw [← he i]
  by_cases hu : old u ∈ a
  · simp only [if_pos hu, if_pos (flags.mp hu)] at h ⊢
    grind only
  · simp only [if_neg hu, if_neg (fun hv => hu (flags.mpr hv))] at h ⊢
    grind only

structure Protected (d : V → V → R) (k : R) (r : Rows R V) (u v : V)
    (a : List (Point V R)) (p : Point V R) : Prop where
  none : 0 ≤ score d k r a
  one : travel d p u ≤ score d k r (old u :: a)
  other : travel d p v ≤ score d k r (old v :: a)
  both : d u v ≤ score d k r (old u :: old v :: a)
  lower : d u v + travel d p u + travel d p v ≤ 2 * score d k r (old u :: old v :: a)
  upper : d u v + travel d p u + travel d p v ≤
    2 * (score d k r a + unhit r u v a + d u v)

theorem Joint.protected (j : Joint d S E k r) (m : Metric d) (half : Halves R)
    (e : Seam d S E u v) (h : Private d S E u v a) {p} (hp : p ∈ a) :
    Protected d k r u v a p := by
  have n : Pays d k r a := h.test e j false false
  have x : Pays d k r (old u :: a) := h.test e j true false
  have y : Pays d k r (old v :: a) := h.test e j false true
  have b : Pays d k r (old u :: old v :: a) := h.test e j true true
  have hn : (old u :: old v :: a).Nodup := by simp [e.ne, h.left, h.right, h.nd]
  have ht : ∀ q ∈ old u :: old v :: a, Allowed d S E q :=
    List.forall_mem_cons.mpr ⟨e.first, List.forall_mem_cons.mpr ⟨e.second, h.ok⟩⟩
  refine ⟨n.1 (List.ne_nil_of_mem hp), ?_, ?_, ?_, ?_, ?_⟩
  · exact x.2 (old u) (.head _) _ (.tail _ hp) (fun eq => h.left (eq.symm ▸ hp))
  · exact y.2 (old v) (.head _) _ (.tail _ hp) (fun eq => h.right (eq.symm ▸ hp))
  · exact b.2 (old v) (.tail _ (.head _)) (old u) (.head _) (by simp [Ne.symm e.ne])
  · have hl := j.semiperimeter m half e hn ht (.tail _ (.tail _ hp)) (by simp)
    rw [unhit_end r u v _ (.inl (.head _)), if_pos (List.mem_cons_self)] at hl
    grind only
  · have hu := j.semiperimeter m half e h.nd h.ok hp (by simp [h.left, h.right])
    rw [if_neg h.left] at hu
    exact hu

end
end K33e.Protection
