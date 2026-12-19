import K33e.Decomposition.MarkPatterns
import K33e.Weights.TorsoJoin
import K33e.Small.Star
import K33e.Small.SmallMetric

/-!
# The triangular prism with attachments on matching edges

Replace each terminal triangle by a star. A branch between the two new
centers now consists of three edges. First triangulate the branch with a
virtual edge to the far tip, then glue the three branches along the pair
of new centers. All auxiliary lengths come from the same extended metric.
-/

namespace K33e.Protection

noncomputable section

namespace PrismPath

variable {W : Type} {d : W → W → ℝ} {S T : W → Prop} {E F : Graph W}

def tri (p u v : W) (z : W) := z = p ∨ z = u ∨ z = v

def clique (S : W → Prop) (x y : W) := S x ∧ S y ∧ x ≠ y

structure Piece (d : W → W → ℝ) (S : W → Prop) (E : Graph W) : Prop where
  inside : ∀ x y, E x y → S x ∧ S y ∧ x ≠ y
  joint : ∃ k r, Joint d S E k r

theorem Piece.join (s : Piece d S E) (t : Piece d T F) (m : Metric d)
    (p q : W) (left : E p q) (right : F p q) (common : ∀ z, S z → T z → z = p ∨ z = q) :
    Piece d (fun z => S z ∨ T z) (fun x y => E x y ∨ F x y) := by
  obtain ⟨a, b, ne⟩ := s.inside _ _ left
  obtain ⟨c, e, _⟩ := t.inside _ _ right
  have patch : Patch d S T E F p q :=
    ⟨⟨a, b, left, ne⟩, ⟨c, e, right, ne⟩, common, s.inside, t.inside⟩
  constructor
  · rintro x y (edge | edge)
    · obtain ⟨hx, hy, h⟩ := s.inside _ _ edge
      exact ⟨.inl hx, .inl hy, h⟩
    · obtain ⟨hx, hy, h⟩ := t.inside _ _ edge
      exact ⟨.inr hx, .inr hy, h⟩
  · obtain ⟨_, _, j⟩ := s.joint
    obtain ⟨_, _, k⟩ := t.joint
    exact ⟨_, _, patch.joint m (fun x => ⟨x / 2, by ring⟩) j k⟩

def vertices (p q u v : W) (z : W) := tri p u v z ∨ tri p v q z

def edges (p q u v : W) (x y : W) :=
  clique (tri p u v) x y ∨ clique (tri p v q) x y

def network (p q : W) (t : Fin 6 → W) (x y : W) :=
  (edges p q (t 0) (t 3) x y ∨ edges p q (t 1) (t 4) x y) ∨
    edges p q (t 2) (t 5) x y

def Triangles (d : W → W → ℝ) :=
  ∀ a b c : W, ∃ k r, Joint d (tri a b c) (clique (tri a b c)) k r

theorem branch (m : Metric d) (base : Triangles d) (p q u v : W)
    (np : v ≠ p) (nq : u ≠ q) : Piece d (vertices p q u v) (edges p q u v) := by
  have one (a b c : W) : Piece d (tri a b c) (clique (tri a b c)) :=
    ⟨fun _ _ h => h, base _ _ _⟩
  exact (one p u v).join (one p v q) m p v
    ⟨.inl rfl, .inr (.inr rfl), Ne.symm np⟩
    ⟨.inl rfl, .inr (.inl rfl), Ne.symm np⟩
    (by unfold tri; grind)

theorem certified (m : Metric d) (base : Triangles d) (p q : W) (t : Fin 6 → W)
    (ne : p ≠ q) (np : ∀ i, t i ≠ p) (nq : ∀ i, t i ≠ q)
    (inj : ∀ ⦃i j⦄, t i = t j → i = j)
    (cover : ∀ x, x = p ∨ x = q ∨ ∃ i, t i = x) :
    Certified d (network p q t) (network p q t) := by
  have pv (i j) := branch m base p q (t i) (t j) (np _) (nq _)
  have pq (i j) : edges p q (t i) (t j) p q :=
    .inr ⟨.inl rfl, .inr (.inr rfl), ne⟩
  have inter (a b c e : Fin 6) (sep : a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e) (z : W)
      (h : vertices p q (t a) (t b) z) (g : vertices p q (t c) (t e) z) :
      z = p ∨ z = q := by
    have ac : t a ≠ t c := fun h => sep.1 (inj h)
    have ae : t a ≠ t e := fun h => sep.2.1 (inj h)
    have bc : t b ≠ t c := fun h => sep.2.2.1 (inj h)
    have be : t b ≠ t e := fun h => sep.2.2.2 (inj h)
    unfold vertices tri at h g
    grind
  have ab := (pv 0 3).join (pv 1 4) m p q (pq _ _) (pq _ _) (inter 0 3 1 4 (by decide))
  have abc := ab.join (pv 2 5) m p q (.inl (pq _ _)) (pq _ _) (by
    rintro z (hz | hz) ht
    · exact inter 0 3 2 5 (by decide) z hz ht
    · exact inter 1 4 2 5 (by decide) z hz ht)
  obtain ⟨k, r, j⟩ := abc.joint
  refine ⟨k, r, j.restrict ?_ (fun _ _ e => e), fun x y e _ => j.tight x y e⟩
  intro x _
  rcases cover x with rfl | rfl | ⟨i, rfl⟩
  · exact .inr (.inl (.inl rfl))
  · exact .inr (.inr (.inr (.inr rfl)))
  have all : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [vertices, tri]

theorem matching (p q : W) (t : Fin 6 → W) {i j : Fin 6} (ne : t i ≠ t j)
    (modEq : i.val % 3 = j.val % 3) : network p q t (t i) (t j) := by
  have cases : ∀ x y : Fin 6, x ≠ y → x.val % 3 = y.val % 3 →
      (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨ (x = 1 ∧ y = 4) ∨
      (x = 4 ∧ y = 1) ∨ (x = 2 ∧ y = 5) ∨ (x = 5 ∧ y = 2) := by decide
  rcases cases i j (fun h => ne (congrArg t h)) modEq with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [network, edges, clique, tri, ne]

theorem via (m : Metric d) {p x y : W} (xp : E x p) (py : E p y)
    (eq : d x p + d p y = d x y) : Geodesic d E x y :=
  .step xp (.step py (.stay _) (by rw [m.diag, add_zero])) eq.symm

theorem rays (p q : W) (t : Fin 6 → W)
    (np : ∀ i, t i ≠ p) (nq : ∀ i, t i ≠ q) (i : Fin 6) :
    (i < 3 → network p q t (t i) p ∧ network p q t p (t i)) ∧
    (¬ i < 3 → network p q t (t i) q ∧ network p q t q (t i)) := by
  have all : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have pn (j) := Ne.symm (np j)
  have qn (j) := Ne.symm (nq j)
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [network, edges, clique, tri, np, nq, pn, qn]

theorem option_finite (finite : Enumerated W) : Enumerated (Option W) := by
  obtain ⟨xs, all⟩ := finite
  refine ⟨none :: xs.map some, ?_⟩
  rintro (_ | x)
  · exact List.mem_cons_self
  · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x, all x, rfl⟩))

end PrismPath

open PrismPath

/-- Matching edges survive with their two endpoints. Every original
triangle edge is simulated by a shortest walk through its star center. -/
theorem prism_augmented {V : Type} {G M : Graph V} {d : V → V → ℝ} {f : Fin 6 → V}
    (m : Metric d) (iso : VertexIso Prism G f) (marks : PrismMatching M f)
    (sub : ∀ ⦃x y⦄, M x y → G x y) : Augmented d G M := by
  let p : Option (Option V) := some none
  let q : Option (Option V) := none
  let emb (x : V) := some (some x)
  let t (i : Fin 6) := emb (f i)
  let d₁ := Star.distance d (f 0) (f 1) (f 2)
  let D := Star.distance d₁ (some (f 3)) (some (f 4)) (some (f 5))
  have first : Metric d₁ := Star.metric m _ _ _
  have md : Metric D := Star.metric first _ _ _
  have inj : ∀ ⦃x y⦄, emb x = emb y → x = y := fun _ _ h => Option.some.inj (Option.some.inj h)
  have tinj : ∀ ⦃i j⦄, t i = t j → i = j := fun _ _ e => iso.injective (inj e)
  have np (i) : t i ≠ p := by simp [p, t, emb]
  have nq (i) : t i ≠ q := by simp [q, t, emb]
  have finite : Enumerated V := by
    refine ⟨[f 0, f 1, f 2, f 3, f 4, f 5], ?_⟩
    intro x
    obtain ⟨i, rfl⟩ := iso.surjective x
    have all : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases all i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have cover : ∀ x, x = p ∨ x = q ∨ ∃ i, t i = x := by
    rintro (_ | (_ | x))
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · obtain ⟨i, rfl⟩ := iso.surjective x
      exact .inr (.inr ⟨i, rfl⟩)
  have cert := certified md (fun a b c => joint_three md a b c) p q t
    (by simp [p,q]) np nq tinj cover
  refine ⟨_, D, _, _, emb, option_finite (option_finite finite), md, cert, inj,
    fun _ _ => rfl, ?_, ?_⟩
  · intro x y e
    obtain ⟨i, rfl⟩ := iso.surjective x
    obtain ⟨j, rfl⟩ := iso.surjective y
    have ne := ((iso.edge _ _).mpr (sub e)).1
    exact matching p q t (fun h => ne (tinj h)) (marks i j e)
  · intro x y e
    obtain ⟨i, rfl⟩ := iso.surjective x
    obtain ⟨j, rfl⟩ := iso.surjective y
    obtain ⟨ne, tri | same⟩ := (iso.edge _ _).mpr e
    · have heads := rays p q t np nq i
      have tails := rays p q t np nq j
      have diff : f i ≠ f j := fun h => ne (iso.injective h)
      by_cases head : i < 3
      · have tail : j < 3 := by omega
        have tip (a : Fin 6) (ha : a < 3) : Star.tip (f 0) (f 1) (f 2) (f a) := by
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 from by omega) with rfl | rfl | rfl <;>
            simp [Star.tip]
        exact via md (heads.1 head).1 (tails.1 tail).2
          (Star.sides m (tip i head) (tip j tail) diff)
      · have tail : ¬ j < 3 := by omega
        have tip (a : Fin 6) (ha : ¬ a < 3) :
            Star.tip (some (f 3)) (some (f 4)) (some (f 5)) (some (f a)) := by
          rcases (show a = 3 ∨ a = 4 ∨ a = 5 from by omega) with rfl | rfl | rfl <;>
            simp [Star.tip]
        exact via md (heads.2 head).1 (tails.2 tail).2
          (Star.sides first (tip i head) (tip j tail) (fun h => diff (Option.some.inj h)))
    · exact .step (matching p q t (fun h => ne (tinj h)) same) (.stay _) (by rw [md.diag, add_zero])

end
end K33e.Protection
