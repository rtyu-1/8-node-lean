import K33e.Weights.Protection

/-! Gluing two pseudometrics along a pair of equally spaced poles.
The disjoint sum retains each copy of a pole at zero mutual distance. -/

namespace K33e.Protection
open Lean.Grind Std

noncomputable section

variable {U W R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R] {d : U → U → R} {e : W → W → R}

def sumDist (d : U → U → R) (e : W → W → R) (a b : U) (c f : W) :
    U ⊕ W → U ⊕ W → R
  | .inl x, .inl y => d x y
  | .inr x, .inr y => e x y
  | .inl x, .inr y | .inr y, .inl x =>
      shorter (d x a + e c y) (d x b + e f y)

private theorem via_other (md : Metric d) (me : Metric e) (a b : U) (c f : W)
    (eq : d a b = e c f) (x y : U) (z : W) :
    d x y ≤ shorter (d x a + e c z) (d x b + e f z) +
      shorter (d y a + e c z) (d y b + e f z) := by
  have l := shorter_cases (d x a + e c z) (d x b + e f z)
  have r := shorter_cases (d y a + e c z) (d y b + e f z)
  have nc := me.nonneg c z
  have nf := me.nonneg f z
  have sep := me.tri c f z
  rw [me.sym z f] at sep
  have xy := md.tri x y a
  have yx := md.tri x y b
  have ay := md.tri a y b
  have by' := md.tri b y a
  rw [md.sym a y] at xy ay
  rw [md.sym b y] at yx by'
  rw [md.sym b y] at ay
  rw [md.sym a y, md.sym b a] at by'
  grind only

private theorem across (md : Metric d) (a b : U) (x y : U) (s t : R) :
    shorter (d x a + s) (d x b + t) ≤
      d x y + shorter (d y a + s) (d y b + t) := by
  have l := shorter_le (d x a + s) (d x b + t)
  have r := shorter_cases (d y a + s) (d y b + t)
  have xa := md.tri x a y
  have xb := md.tri x b y
  grind only

theorem sumMetric (md : Metric d) (me : Metric e) (a b : U) (c f : W)
    (eq : d a b = e c f) : Metric (sumDist d e a b c f) := by
  have cm (x y : R) : x + y = y + x := by grind only
  have rev (x : U) (y : W) :
      shorter (d x a + e c y) (d x b + e f y) =
      shorter (e y c + d a x) (e y f + d b x) := by
    rw [md.sym x a, md.sym x b, me.sym c y, me.sym f y,
      cm (d a x), cm (d b x)]
  have nn (x : U) (y : W) : 0 ≤ shorter (d x a + e c y) (d x b + e f y) := by
    have p := shorter_cases (d x a + e c y) (d x b + e f y)
    have u := md.nonneg x a
    have v := md.nonneg x b
    have i := me.nonneg c y
    have j := me.nonneg f y
    grind only
  constructor
  · rintro (x | x) (y | y)
    · exact md.nonneg _ _
    · exact nn _ _
    · exact nn _ _
    · exact me.nonneg _ _
  · rintro (x | x)
    · exact md.diag _
    · exact me.diag _
  · rintro (x | x) (y | y)
    · exact md.sym _ _
    · rfl
    · rfl
    · exact me.sym _ _
  · rintro (x | x) (y | y) (z | z) <;> simp only [sumDist]
    · exact md.tri _ _ _
    · exact via_other md me a b c f eq x y z
    · exact across md a b x z _ _
    · rw [rev x y, rev x z, me.sym z y, cm _ (e y z)]
      exact across me c f y z _ _
    · rw [md.sym z y, cm _ (d y z)]
      exact across md a b y z _ _
    · rw [rev y x, rev y z]
      exact across me c f x z _ _
    · rw [rev z x, rev z y]
      exact via_other me md c f a b eq.symm x y z
    · exact me.tri _ _ _

theorem sumDist_first (md : Metric d) (me : Metric e) (a b : U) (c f : W) :
    sumDist d e a b c f (.inl a) (.inr c) = 0 := by
  simp only [sumDist, md.diag, me.diag]
  unfold shorter
  have x := md.nonneg a b
  have y := me.nonneg f c
  split <;> grind only

theorem sumDist_second (md : Metric d) (me : Metric e) (a b : U) (c f : W) :
    sumDist d e a b c f (.inl b) (.inr f) = 0 := by
  simp only [sumDist, md.diag, me.diag]
  unfold shorter
  have x := md.nonneg b a
  have y := me.nonneg c f
  split <;> grind only

end
end K33e.Protection
