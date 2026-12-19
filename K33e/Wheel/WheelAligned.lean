import K33e.Wheel.WheelPure
import K33e.Graph.WheelOrder
import K33e.Weights.Geodesic

/-!
# Common orientation of rim edges

Two disjoint walks joining alternating rim endpoints cannot exist. One
would have to avoid the hub, but either of the two ways around the rim
passes through an endpoint of the other walk. Applying this to sets of
points on shortest walks proves the same matching inequality in every
intrinsic pseudometric, including those with zero-length edges.
-/

namespace K33e.Wheel

open K33e.Protection
variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V}
    {D : V → V → ℝ}

private theorem boundary (P S : V → Prop) {x y : V}
    (p : Walk G P x y) (hx : S x) (hy : ¬ S y) :
    ∃ a b, S a ∧ ¬ S b ∧ P a ∧ P b ∧ G a b := by
  induction p with
  | stay => exact False.elim (hy hx)
  | hop ex ey e => exact ⟨_, _, hx, hy, ex, ey, e⟩
  | @join x z y _ _ ih jh =>
    by_cases hz : S z
    · exact jh hz hy
    · exact ih hx hz

private theorem wrap {i : Nat} (hi : i < k) : (i + 1) % k = if i+1 = k then 0 else i+1 := by
  split
  · next eq => rw [eq, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem meet (w : WheelOrder G h k r) (sym : Undirected G) {i j : Nat}
    (lt : i < j) (hj : j < k) (P Q : V → Prop)
    (p : Walk G P (r i) (r j))
    (q : Walk G Q (r ((i+1)%k)) (r ((j+1)%k))) :
    ∃ x, P x ∧ Q x := by
  let S (z : V) := ∃ t, i < t ∧ t ≤ j ∧ r t = z
  have hi : i < k := by omega
  have hfirst : ¬S (r i) := by
    rintro ⟨t, a, b, e⟩
    have := w.injective (by omega) hi e
    omega
  have hlast : S (r j) := ⟨j, lt, Nat.le_refl _, rfl⟩
  have hin : S (r ((i+1)%k)) := by
    rw [Nat.mod_eq_of_lt (by omega : i+1 < k)]
    exact ⟨i+1, by omega, by omega, rfl⟩
  have hout : ¬ S (r ((j+1)%k)) := by
    rintro ⟨t, a, b, e⟩
    have eq := w.injective (by omega) (Nat.mod_lt _ (by omega : 0 < k)) e
    rw [wrap hj] at eq
    split at eq <;> omega
  have ends (a b : V) (ha : S a) (hb : ¬ S b) (e : G a b) :
      b = h ∨ (a = r ((i+1)%k) ∧ b = r i) ∨ (a = r j ∧ b = r ((j+1)%k)) := by
    obtain ⟨x, lo, up, rfl⟩ := ha
    rcases w.cover b with hit | ⟨y, hy, rfl⟩
    · exact .inl hit
    right
    have out : ¬(i < y ∧ y ≤ j) := fun m => hb ⟨y, m.1, m.2, rfl⟩
    have edge := (w.rim (by omega) hy).mp e
    unfold RimEdge at edge
    have cases : (x = (i+1)%k ∧ y = i) ∨ (x = j ∧ y = (j+1)%k) := by
      rw [wrap hi, wrap hj]
      split <;> split <;> omega
    exact cases.imp (fun m => ⟨congrArg r m.1, congrArg r m.2⟩)
      (fun m => ⟨congrArg r m.1, congrArg r m.2⟩)
  obtain ⟨a,b,ha,hb,pa,pb,ab⟩ := boundary P S (p.reverse sym) hlast hfirst
  obtain ⟨c,e,hc,he,qc,qe,ce⟩ := boundary Q S q hin hout
  rcases ends a b ha hb ab with rfl | ⟨eq,_⟩ | ⟨_,eq⟩
  · rcases ends c e hc he ce with eq | ⟨_,eq⟩ | ⟨eq,_⟩
    · exact ⟨b, pb, eq ▸ qe⟩
    · exact ⟨r i, p.ends.1, eq ▸ qe⟩
    · exact ⟨r j, p.ends.2, eq ▸ qc⟩
  · exact ⟨_, eq ▸ pa, q.ends.1⟩
  · exact ⟨_, eq ▸ pb, q.ends.2⟩

private theorem interval_walk (m : Metric D) {x y : V} (p : Geodesic D G x y) :
    Walk G (fun z => D x z + D z y = D x y) x y := by
  induction p with
  | stay x => exact .stay (by simp [m.diag])
  | @step x a y e _ eq ih =>
    refine .join (.hop (by simp [m.diag]) eq.symm e) (ih.weaken ?_)
    intro z hz
    linarith only [hz, eq, m.tri x z a, m.tri x y z]

theorem intrinsic_aligned (w : WheelOrder G h k r) (sym : Undirected G)
    (m : Metric D) (geo : Intrinsic D G) : Aligned D (clockwise r k) := by
  rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩ ne
  have ordered (i j : Nat) (lt : i < j) (hj : j < k) :
      D (r i) (r ((j+1)%k)) + D (r ((i+1)%k)) (r j) ≤
        D (r i) (r j) + D (r ((i+1)%k)) (r ((j+1)%k)) := by
    obtain ⟨x, p, q⟩ := meet w sym lt hj _ _ (interval_walk m (geo _ _))
      (interval_walk m (geo _ _))
    linarith only [p, q, m.tri (r i) (r ((j+1)%k)) x, m.tri (r ((i+1)%k)) (r j) x]
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact ordered i j lt hj
  · subst i
    exact False.elim (ne ⟨rfl, rfl⟩)
  · have h := ordered j i gt hi
    rw [m.sym (r j) _, m.sym (r ((j+1)%k)) _, m.sym (r j) (r i),
      m.sym (r ((j+1)%k)) (r ((i+1)%k)), add_comm] at h
    exact h

end K33e.Wheel
