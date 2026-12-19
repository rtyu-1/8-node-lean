import K33e.Weights.Weld
import K33e.Weights.GeoTorso

/-! Joining independently expanded torsos, allowing each to have
arbitrarily many extra vertices for relaying its old transmissions. -/
namespace K33e.Side
open Lean.Grind Std Protection
noncomputable section
open Classical

variable {V W R : Type} {G M : Graph V} {a b : V} {L : V → Prop} {s : Side G a b L}
  {d : V → V → R} {D : W → W → R}

def combineMap (L : V → Prop) (a b : V) (f : Subtype L → W)
    (g : Subtype (other L a b) → W) (x : V) : W :=
  if h : L x then f ⟨x,h⟩ else g ⟨x,.inl h⟩

variable [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem shorter_eq {x y z : R} (hx : z ≤ x) (hy : z ≤ y) (eq : z = x ∨ z = y) :
    shorter x y = z := by
  unfold shorter
  split <;> grind only

/-- The common-pole condition eliminates cross-side identifications.
The distance formula uses an actual shortest walk in the original graph. -/
theorem combine_embedding (s : Side G a b L) (sym : Undirected G) (m : Metric d)
    (geo : Intrinsic d G) (m' : Metric D)
    (f : Subtype L → W) (g : Subtype (other L a b) → W)
    (lf : Embedding (fun x y : Subtype L => d x.val y.val) D f)
    (rg : Embedding (fun x y : Subtype (other L a b) => d x.val y.val) D g)
    (first : f ⟨a,s.left⟩ = g ⟨a,.inr (.inl rfl)⟩)
    (second : f ⟨b,s.right⟩ = g ⟨b,.inr (.inr rfl)⟩)
    (common : ∀ x y, f x = g y → f x = f ⟨a,s.left⟩ ∨ f x = f ⟨b,s.right⟩)
    (cross : ∀ x y, D (f x) (g y) =
      shorter (d x.val a + d a y.val) (d x.val b + d b y.val)) :
    ∃ h : V → W, Embedding d D h ∧ (∀ x, h x.val = f x) ∧ (∀ y, h y.val = g y) := by
  let h := combineMap L a b f g
  have onL (x : Subtype L) : h x.val = f x := by simp [h, combineMap, x.property]
  have onR (y : Subtype (other L a b)) : h y.val = g y := by
    rcases y with ⟨y,hy⟩
    by_cases ly : L y
    · rw [show h y = f ⟨y,ly⟩ from onL ⟨y,ly⟩]
      rcases Or.resolve_left hy (fun n => n ly) with rfl|rfl
      · exact first
      · exact second
    · simp [h, combineMap, ly]
  have different (x y : V) (hx : L x) (hy : ¬L y) : h x ≠ h y := by
    intro he
    let p : Subtype L := ⟨x,hx⟩
    let q : Subtype (other L a b) := ⟨y,.inl hy⟩
    have eq : f p = g q := (onL p).symm.trans (he.trans (onR q))
    apply hy
    rcases common p q eq with h₁|h₂
    · have ya : y = a := congrArg Subtype.val (rg.inj (eq.symm.trans (h₁.trans first)))
      exact ya.symm ▸ s.left
    · have yb : y = b := congrArg Subtype.val (rg.inj (eq.symm.trans (h₂.trans second)))
      exact yb.symm ▸ s.right
  have metric_cross (x y : V) (hx : L x) (hy : ¬L y) : D (h x) (h y) = d x y := by
    have eq := cross ⟨x,hx⟩ ⟨y,.inl hy⟩
    rw [← onL, ← onR] at eq
    exact eq.trans (shorter_eq (m.tri x y a) (m.tri x y b) (s.via sym m geo hx hy))
  refine ⟨h, ⟨?_, ?_⟩, onL, onR⟩
  · intro x y he
    by_cases hx : L x <;> by_cases hy : L y
    · have eq := (onL ⟨x,hx⟩).symm.trans (he.trans (onL ⟨y,hy⟩))
      exact congrArg Subtype.val (lf.inj eq)
    · exact False.elim (different _ _ hx hy he)
    · exact False.elim (different _ _ hy hx he.symm)
    · have eq := (onR ⟨x,.inl hx⟩).symm.trans (he.trans (onR ⟨y,.inl hy⟩))
      exact congrArg Subtype.val (rg.inj eq)
  · intro x y
    by_cases hx : L x <;> by_cases hy : L y
    · have eq := lf.iso ⟨x,hx⟩ ⟨y,hy⟩
      rw [← onL, ← onL] at eq
      exact eq
    · exact metric_cross _ _ hx hy
    · rw [m'.sym, m.sym]; exact metric_cross _ _ hy hx
    · have eq := rg.iso ⟨x,.inl hx⟩ ⟨y,.inl hy⟩
      rw [← onR, ← onR] at eq
      exact eq

theorem augmented (s : Side G a b L) (sym : Undirected G) (simple : Loopless G)
    (sub : ∀ ⦃x y⦄, M x y → G x y) (ne : a ≠ b) (m : Metric d) (half : Halves R)
    (geo : Intrinsic d G)
    (left : Augmented (fun x y : Subtype L => d x.val y.val) (torso G a b L) (marks M a b L))
    (right : Augmented (fun x y : Subtype (other L a b) => d x.val y.val)
      (torso G a b (other L a b)) (marks M a b (other L a b))) :
    Augmented d G M := by
  obtain ⟨U, du, A, E, f, finL, mu, cu, injf, isof, markf, gf⟩ := left
  obtain ⟨Z, dz, B, F, g, finR, mz, cz, injg, isog, markg, gg⟩ := right
  let a₁ : Subtype L := ⟨a,s.left⟩
  let b₁ : Subtype L := ⟨b,s.right⟩
  let a₂ : Subtype (other L a b) := ⟨a,.inr (.inl rfl)⟩
  let b₂ : Subtype (other L a b) := ⟨b,.inr (.inr rfl)⟩
  have n₁ : f a₁ ≠ f b₁ := fun h => ne (congrArg Subtype.val (injf h))
  have n₂ : g a₂ ≠ g b₂ := fun h => ne (congrArg Subtype.val (injg h))
  have length : du (f a₁) (f b₁) = dz (g a₂) (g b₂) :=
    (isof a₁ b₁).trans (isog a₂ b₂).symm
  obtain ⟨W, D, i, j, md, w⟩ := weld mu mz n₁ n₂ length
  have e₁ : E (f a₁) (f b₁) := markf _ _ (.inl (.inl ⟨rfl, rfl⟩))
  have e₂ : F (g a₂) (g b₂) := markg _ _ (.inl (.inl ⟨rfl, rfl⟩))
  have cert := w.certified md half cu cz n₁ e₁ e₂
  have ef : Embedding (fun x y : Subtype L => d x.val y.val) D (i ∘ f) :=
    ⟨fun _ _ h => injf (w.left.inj h), fun x y => (w.left.iso _ _).trans (isof x y)⟩
  have eg : Embedding (fun x y : Subtype (other L a b) => d x.val y.val) D (j ∘ g) :=
    ⟨fun _ _ h => injg (w.right.inj h), fun x y => (w.right.iso _ _).trans (isog x y)⟩
  have shared : ∀ x y, (i ∘ f) x = (j ∘ g) y →
      (i ∘ f) x = (i ∘ f) a₁ ∨ (i ∘ f) x = (i ∘ f) b₁ :=
    fun x y eq => w.common (i (f x)) ⟨_,rfl⟩ ⟨_,eq.symm⟩
  have cross (x : Subtype L) (y : Subtype (other L a b)) :
      D (i (f x)) (j (g y)) =
        shorter (d x.val a + d a y.val) (d x.val b + d b y.val) := by
    rw [w.cross, isof, isof, isog, isog]
  obtain ⟨h, emb, onL, onR⟩ :=
    s.combine_embedding sym m geo md _ _ ef eg w.first w.second shared cross
  refine ⟨W, D, combined i j A B, retained i j E F, h, finite_images finL finR w.cover,
    md, cert, emb.inj, emb.iso, ?_, ?_⟩
  · intro x y e
    have n : h x ≠ h y := by
      intro eq
      have eqxy := emb.inj eq
      subst y
      exact simple x (sub e)
    rcases s.either_side sym (sub e) with ⟨hx, hy⟩|⟨hx, hy⟩
    · exact .inl ⟨⟨_,_,(onL ⟨x,hx⟩).symm,(onL ⟨y,hy⟩).symm,
        markf ⟨x,hx⟩ ⟨y,hy⟩ (.inr e)⟩, n⟩
    · exact .inr ⟨⟨_,_,(onR ⟨x,hx⟩).symm,(onR ⟨y,hy⟩).symm,
        markg ⟨x,hx⟩ ⟨y,hy⟩ (.inr e)⟩, n⟩
  · intro x y e
    rcases s.either_side sym e with ⟨hx, hy⟩|⟨hx, hy⟩
    · have path := gf ⟨x,hx⟩ ⟨y,hy⟩ (.inl e)
      have lx : h x = i (f ⟨x,hx⟩) := onL ⟨x,hx⟩
      have ly : h y = i (f ⟨y,hy⟩) := onL ⟨y,hy⟩
      rw [lx, ly]
      exact w.left.geodesic path fun _ _ z => .inl ⟨_,_,rfl,rfl,z⟩
    · have path := gg ⟨x,hx⟩ ⟨y,hy⟩ (.inl e)
      have rx : h x = j (g ⟨x,hx⟩) := onR ⟨x,hx⟩
      have ry : h y = j (g ⟨y,hy⟩) := onR ⟨y,hy⟩
      rw [rx, ry]
      exact w.right.geodesic path fun _ _ z => .inr ⟨_,_,rfl,rfl,z⟩

end
end K33e.Side
