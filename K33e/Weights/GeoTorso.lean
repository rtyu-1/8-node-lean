import K33e.Weights.Geodesic

/-! Restriction of an intrinsic pseudometric to a torso. Every excursion
through the opposite side can be shortened to one virtual edge. -/
namespace K33e

open Std Lean.Grind
variable {V R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]
    {G : Graph V} {d : V → V → R} {L : V → Prop} {a b x y : V}

theorem Side.shortcut (s : Side G a b L) (sym : Undirected G) (m : Protection.Metric d)
    (p : Geodesic d G x y) (hy : L y) :
    let g := Geodesic (fun i j : Subtype L => d i.val j.val) (torso G a b L)
    (∀ hx : L x, g ⟨x,hx⟩ ⟨y,hy⟩) ∧
    (¬ L x → ∃ z : Subtype L, (z.val = a ∨ z.val = b) ∧
       g z ⟨y,hy⟩ ∧ d x y = d x z.val + d z.val y) := by
  induction p with
  | stay x => exact ⟨fun _ => .stay _, fun n => False.elim (n hy)⟩
  | @step x z y xz _ length ih =>
    obtain ⟨inside,outside⟩ := ih hy
    by_cases hz : L z
    · exact ⟨fun _ => .step (.inl xz) (inside hz) length,
        fun nx => ⟨⟨z,hz⟩,s.boundary (sym xz) hz nx,inside hz,length⟩⟩
    obtain ⟨w, hw, hpath, hlen⟩ := outside hz
    have sh : d x y = d x w.val + d w.val y := by
      have := m.tri x y w.val
      have := m.tri x w.val z
      grind only
    constructor
    · intro hx
      by_cases eq : x = w.val
      · have same : (⟨x,hx⟩ : Subtype L) = w := Subtype.ext eq
        rw [same]
        exact hpath
      exact .step (.inr ⟨s.boundary xz hx hz,hw,eq⟩) hpath sh
    · exact fun _ => ⟨w,hw,hpath,sh⟩

theorem Side.intrinsic (s : Side G a b L) (sym : Undirected G)
    (m : Protection.Metric d) (geo : Intrinsic d G) :
    Intrinsic (fun x y : Subtype L => d x.val y.val) (torso G a b L) :=
  fun x y => (s.shortcut sym m (geo x.val y.val) y.property).1 x.property

/-- Each route from a private vertex to the other side traverses a pole.
The pole lies on a shortest path, even when its cost is zero. -/
theorem Side.via (s : Side G a b L) (sym : Undirected G)
    (m : Protection.Metric d) (geo : Intrinsic d G) (hx : L x) (hy : ¬ L y) :
    d x y = d x a + d a y ∨ d x y = d x b + d b y := by
  obtain ⟨w, hw, _, h⟩ := (s.shortcut sym m (geo y x) hx).2 hy
  rw [m.sym y x, m.sym y w.val, m.sym w.val x] at h
  rcases hw with e | e
  · left; rw [e] at h; grind only
  · right; rw [e] at h; grind only

end K33e
