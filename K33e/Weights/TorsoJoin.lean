import K33e.Weights.JointTree
import K33e.Weights.Augmented
import K33e.Decomposition.Tracking

/-! Transport the same weighted rows and all their probe tests through
isometric embeddings. This lets two subtypes independently certify the
two torsos before their marks are joined in the ambient block. -/
namespace K33e.Protection
open Lean.Grind Std Point
noncomputable section
open Classical

variable {R U V : Type} {f : U → V} {a b : U} {x y : V}
  {d : U → U → R} {D : V → V → R} {k : R} {r : Rows R U}
  {S : V → Prop} {M : Graph U} {N : Graph V}

def push (f : U → V) (H : U → Prop) (y : V) := ∃ x, f x = y ∧ H x
def pushRows (f : U → V) (r : Rows R U) : Rows R V := r.map fun h => (h.1, push f h.2)

def pushPoint (f : U → V) : Point U R → Point V R
  | old x => old (f x)
  | probe i x y z => probe i (f x) (f y) z

structure Embedding (d : U → U → R) (D : V → V → R) (f : U → V) : Prop where
  inj : ∀ ⦃x y⦄, f x = f y → x = y
  iso : ∀ x y, D (f x) (f y) = d x y

namespace Embedding
variable (e : Embedding d D f)
include e

theorem inside (H : U → Prop) (x : U) : push f H (f x) ↔ H x := by
  constructor
  · rintro ⟨z, eq, h⟩
    exact e.inj eq ▸ h
  · exact fun h => ⟨x, rfl, h⟩

theorem incidence (H : U → Prop) (p : Point U R) :
    sees (push f H) (pushPoint f p) ↔ sees H p := by
  cases p <;> simp only [sees, pushPoint, e.inside]

theorem member (t : List (Point U R)) (x : U) :
    old (f x) ∈ t.map (pushPoint f) ↔ old x ∈ t := by
  constructor
  · intro h
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
    cases p with
    | old z =>
      have hz : f z = f x := Point.old.inj eq
      exact e.inj hz ▸ hp
    | probe => contradiction
  · exact fun h => List.mem_map_of_mem (f := pushPoint f) h

variable [CommRing R]

omit e in
theorem push_mass (r : Rows R U) (p : (V → Prop) → Prop) :
    mass (pushRows f r) p = mass r (fun H => p (push f H)) := by
  unfold mass pushRows
  rw [total_map]

theorem push_lam (k : R) (r : Rows R U) (x : U) :
    lam k (pushRows f r) (f x) = lam k r x := by
  simp only [lam, push_mass, e.inside]

theorem tight (t : Tight d k r a b) : Tight D k (pushRows f r) (f a) (f b) := by
  simp only [Tight, push_mass, e.inside, e.iso]
  exact t

theorem push_score (k : R) (r : Rows R U) (t : List (Point U R)) :
    score D k (pushRows f r) (t.map (pushPoint f)) = score d k r t := by
  have event : mass (pushRows f r) (hit (t.map (pushPoint f))) = mass r (hit t) := by
    rw [push_mass]
    apply mass_congr
    intro H
    constructor
    · rintro ⟨p, hp, sees⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, (e.incidence H q).mp sees⟩
    · rintro ⟨q, hq, sees⟩
      exact ⟨_, List.mem_map_of_mem hq, (e.incidence H q).mpr sees⟩
  unfold score
  rw [event, total_map]
  congr 1
  apply total_congr
  intro p _
  cases p <;> simp only [pushPoint, change, e.push_lam, e.iso, e.member]

theorem geodesic {G : Graph U} {H : Graph V} (p : Geodesic d G a b)
    (edge : ∀ a b, G a b → H (f a) (f b)) : Geodesic D H (f a) (f b) := by
  induction p with
  | stay => exact .stay _
  | step h _ len ih => exact .step (edge _ _ h) ih (by simp only [e.iso, len])

variable [LE R]

theorem push_travel (p : Point U R) (x : U) :
    travel D (pushPoint f p) (f x) = travel d p x := by
  cases p <;> simp only [pushPoint, travel, e.iso]

theorem push_dist (p q : Point U R) :
    dist D (pushPoint f p) (pushPoint f q) = dist d p q := by
  cases p <;> cases q <;> simp only [pushPoint, dist, travel, e.iso]

theorem lift_list (verts : ∀ z, S z → ∃ x, f x = z)
    (edges : ∀ x y, N x y → ∃ a b, f a = x ∧ f b = y ∧ M a b)
    (t : List (Point V R)) (ok : ∀ p ∈ t, Allowed D S N p) :
    ∃ a : List (Point U R), t = a.map (pushPoint f) ∧ ∀ p ∈ a, Allowed d (fun _ => True) M p := by
  induction t with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p t ih =>
    obtain ⟨op, ot⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a, rfl, good⟩ := ih ot
    cases p with
    | old z =>
      obtain ⟨x, rfl⟩ := verts z op
      exact ⟨old x :: a, rfl, List.forall_mem_cons.mpr ⟨trivial, good⟩⟩
    | probe i x y z =>
      obtain ⟨_, _, h, ne, pos, le⟩ := op
      obtain ⟨p, q, rfl, rfl, hpq⟩ := edges _ _ h
      rw [e.iso] at le
      exact ⟨probe i p q z :: a, rfl, List.forall_mem_cons.mpr
        ⟨⟨trivial, trivial, hpq, fun h => ne (congrArg f h), pos, le⟩, good⟩⟩

theorem joint (j : Joint d (fun _ => True) M k r)
    (verts : ∀ z, S z → ∃ x, f x = z)
    (edges : ∀ x y, N x y → ∃ a b, f a = x ∧ f b = y ∧ M a b) :
    Joint D S N k (pushRows f r) := by
  constructor
  · intro h hh
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hh
    exact j.weights row hr
  · intro z hz
    obtain ⟨x, rfl⟩ := verts z hz
    rw [e.push_lam]
    exact j.corrections _ trivial
  · intro x y h
    obtain ⟨a, b, rfl, rfl, he⟩ := edges x y h
    exact e.tight (j.tight _ _ he)
  · intro t nd ok
    obtain ⟨a, rfl, good⟩ := e.lift_list verts edges t ok
    have na : a.Nodup := List.Pairwise.of_map (pushPoint f)
      (fun _ _ h e => h (congrArg (pushPoint f) e)) nd
    have pay := j.pays _ na good
    unfold Pays
    rw [e.push_score]
    constructor
    · intro n; exact pay.1 (fun h => n (h ▸ rfl))
    · intro p hp q hq ne
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      rw [e.push_dist]
      exact pay.2 _ hx _ hy (fun eq => ne (congrArg (pushPoint f) eq))

end Embedding

variable [CommRing R] [LE R]

theorem Joint.restrict {S T : V → Prop} {E F : Graph V} {r : Rows R V}
    (j : Joint D S E k r) (verts : ∀ x, T x → S x) (edges : ∀ x y, F x y → E x y) :
    Joint D T F k r := by
  refine ⟨j.weights, fun x h => j.corrections x (verts x h),
    fun x y e => j.tight x y (edges x y e), ?_⟩
  intro t nd ok
  apply j.pays t nd
  intro p hp
  have h := ok p hp
  cases p with
  | old x => exact verts _ h
  | probe i x y z =>
    obtain ⟨hx, hy, he, rest⟩ := h
    exact ⟨verts _ hx, verts _ hy, edges _ _ he, rest⟩

theorem Certified.restrict {G H E F : Graph V}
    (c : Certified D G E) (graph : ∀ x y, H x y → G x y) (marks : ∀ x y, F x y → E x y) :
    Certified D H F := by
  obtain ⟨k, r, j, t⟩ := c
  exact ⟨k, r, j.restrict (fun _ h => h) marks, fun x y e => t _ _ (graph x y e)⟩

def edgesOf (f : U → V) (E : Graph U) : Graph V :=
  fun x y => ∃ a b, f a = x ∧ f b = y ∧ E a b

def allOf (f : U → V) (x : V) := ∃ a, f a = x

omit [CommRing R] [LE R] in
theorem Embedding.inside_edges (e : Embedding d D f) (loop : Loopless M) (x y : V)
    (m : edgesOf f M x y) : allOf f x ∧ allOf f y ∧ x ≠ y := by
  obtain ⟨a, b, rfl, rfl, h⟩ := m
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun eq => loop a ((e.inj eq).symm ▸ h)⟩

variable [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Both local certificates may live on other vertex types. The embedding
images cover the new graph. Their marked images can be restricted before
joining, which also allows unused auxiliary marks to be dropped. -/
theorem sew {W : Type} {g : W → V} {d' : W → W → R}
    {A : Graph U} {B F : Graph W} {G E : Graph V} {u v : V}
    (ef : Embedding d D f) (eg : Embedding d' D g) (m : Metric D) (half : Halves R)
    (c₁ : Certified d A M) (c₂ : Certified d' B F)
    (p : Patch D (allOf f) (allOf g) G E u v)
    (cover : ∀ x, allOf f x ∨ allOf g x)
    (mark₁ : ∀ x y, G x y → edgesOf f M x y) (mark₂ : ∀ x y, E x y → edgesOf g F x y) :
    Certified D (fun x y => edgesOf f A x y ∨ edgesOf g B x y) (fun x y => G x y ∨ E x y) := by
  obtain ⟨k, r, j, tight⟩ := c₁
  obtain ⟨l, s, j', tight'⟩ := c₂
  have left : Joint D (allOf f) G k (pushRows f r) := ef.joint j (fun _ h => h) mark₁
  have right : Joint D (allOf g) E l (pushRows g s) := eg.joint j' (fun _ h => h) mark₂
  have result := p.joint m half left right
  refine ⟨_, _, result.restrict (fun x _ => cover x) (fun _ _ h => h), ?_⟩
  rintro x y (⟨a, b, rfl, rfl, e⟩|⟨a, b, rfl, rfl, e⟩) ne
  · exact p.tight_left (right.tight _ _ p.right.edge) ⟨a, rfl⟩ ⟨b, rfl⟩ ne
      (ef.tight (tight a b e (fun eq => ne (congrArg f eq))))
  · exact p.tight_right (left.tight _ _ p.left.edge) ⟨a, rfl⟩ ⟨b, rfl⟩ ne
      (eg.tight (tight' a b e (fun eq => ne (congrArg g eq))))

end
end K33e.Protection

namespace K33e.Side
open Protection Lean.Grind Std

variable {V R : Type} {G M : Graph V} {a b : V} {L : V → Prop}

theorem either_side (s : Side G a b L) (sym : Undirected G) {x y : V} (e : G x y) :
    (L x ∧ L y) ∨ (other L a b x ∧ other L a b y) := by
  by_cases hx : L x
  · by_cases hy : L y
    · exact .inl ⟨hx, hy⟩
    · exact .inr ⟨.inr (s.boundary e hx hy), .inl hy⟩
  · right
    refine ⟨.inl hx, ?_⟩
    by_cases hy : L y
    · exact .inr (s.boundary (sym e) hy hx)
    · exact .inl hy

theorem loopless_marks (n : a ≠ b) (simple : Loopless M) :
    Loopless (marks M a b L) := by
  rintro x (e|h)
  · unfold SamePair at e; grind only
  · exact simple _ h

theorem mark_seam (s : Side G a b L) (M : Graph V) (n : a ≠ b) (D : V → V → R) :
    Seam D (allOf (Subtype.val (p := L))) (edgesOf Subtype.val (marks M a b L)) a b :=
  ⟨⟨⟨_, s.left⟩, rfl⟩, ⟨⟨_, s.right⟩, rfl⟩,
    ⟨⟨_, s.left⟩, ⟨_, s.right⟩, rfl, rfl, .inl (.inl ⟨rfl, rfl⟩)⟩, n⟩

variable [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
  {D : V → V → R}

theorem certified (s : Side G a b L) (sym : Undirected G) (simple : Loopless G)
    (sub : ∀ ⦃x y⦄, M x y → G x y) (ne : a ≠ b) (m : Metric D) (half : Halves R)
    (left : Certified (fun x y : Subtype L => D x.val y.val) (torso G a b L) (marks M a b L))
    (right : Certified (fun x y : Subtype (other L a b) => D x.val y.val)
      (torso G a b (other L a b)) (marks M a b (other L a b))) :
    Certified D G M := by
  have embed (P : V → Prop) : Embedding (fun x y : Subtype P => D x.val y.val) D Subtype.val :=
    ⟨fun _ _ eq => Subtype.ext eq, fun _ _ => rfl⟩
  have lm : Loopless M := fun x e => simple x (sub e)
  have p : Patch D (allOf (Subtype.val (p := L))) (allOf (Subtype.val (p := other L a b)))
      (edgesOf Subtype.val (marks M a b L)) (edgesOf Subtype.val (marks M a b (other L a b))) a b := by
    refine Patch.mk (s.mark_seam M ne D) ((s.otherSide sym).mark_seam M ne D) ?_
      ((embed L).inside_edges (loopless_marks ne lm))
      ((embed (other L a b)).inside_edges (loopless_marks ne lm))
    rintro x ⟨i, rfl⟩ ⟨j, eq⟩
    have h : other L a b i.val := eq ▸ j.property
    exact h.resolve_left (fun n => n i.property)
  have cover : ∀ x, allOf (Subtype.val (p := L)) x ∨ allOf (Subtype.val (p := other L a b)) x := by
    intro x
    by_cases hx : L x
    · exact .inl ⟨⟨_, hx⟩, rfl⟩
    · exact .inr ⟨⟨_, .inl hx⟩, rfl⟩
  apply (sew (embed L) (embed (other L a b)) m half left right p cover
    (fun _ _ h => h) (fun _ _ h => h)).restrict
  · intro x y h
    rcases s.either_side sym h with ⟨hx, hy⟩|⟨hx, hy⟩
    · exact .inl ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, .inl h⟩
    · exact .inr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, .inl h⟩
  · intro x y h
    rcases s.either_side sym (sub h) with ⟨hx, hy⟩|⟨hx, hy⟩
    · exact .inl ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, .inr h⟩
    · exact .inr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, .inr h⟩

end K33e.Side
