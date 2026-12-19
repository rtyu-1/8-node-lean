import K33e.Graph.WheelSectors
import K33e.Graph.SplitHub

/-! A nontrivial hub split on a long wheel already has a hub split of
the five-rim wheel as a minor. The sectors are genuine branch sets. -/
namespace K33e

universe u v
variable {I : Type u} {V : Type v} {H : Graph I} {G : Graph V}
  {h : I} {k : Nat} {r : Nat → I} {f : I → V} {b : V} {t : Nat → Fin 6}

private def sectorBlock (f : I → V) (b : V) (h : I) (r : Nat → I) (k : Nat)
    (t : Nat → Fin 6) : Option (Fin 6) → V → Prop
  | none, x => x = b
  | some a, x => (a = 5 ∧ x = f h) ∨ ∃ i, i < k ∧ t i = a ∧ x = f (r i)

private def reducedHub (G : Graph V) (B : Option (Fin 6) → V → Prop) :
    Graph (Option (Fin 6)) := fun x y =>
  (∀ i j, x = some i → y = some j → i ≠ 5 → j ≠ 5 → Wheel5 i j) ∧
  (∃ u v, B x u ∧ B y v ∧ G u v)

private theorem reducedSym (B : Option (Fin 6) → V → Prop) (sym : Undirected G) :
    Undirected (reducedHub G B) := by
  rintro x y ⟨rim, u, v, p, q, e⟩
  refine ⟨?_, v, u, q, p, sym e⟩
  intro i j p q ni nj
  have r := rim j i q p nj ni
  unfold Wheel5 at *
  omega

private theorem sectorWalk (s : Split H G h f b) (w : WheelOrder H h k r)
    (d : Sectors k t) (a : Fin 6) {i j : Nat}
    (_li : i < k) (lj : j < k) (pi : t i = a) (pj : t j = a) (le : i ≤ j) :
    Walk G (sectorBlock f b h r k t (some a)) (f (r i)) (f (r j)) := by
  apply walkInterval (fun n => f (r n)) le
  · intro n l u
    have lo := d.mono l
    have hi := d.mono u
    exact .inr ⟨n, by omega, by omega, rfl⟩
  · intro n _ u
    have ln : n < k := by omega
    have ln' : n+1 < k := by omega
    exact (s.away (w.outside ln) (w.outside ln')).mp
      ((w.rim ln ln').mpr (.inl rfl))

private theorem sectorModel (s : Split H G h f b) (w : WheelOrder H h k r)
    (d : Sectors k t) (sym : Undirected G) :
    Minor (reducedHub G (sectorBlock f b h r k t)) G := by
  refine ⟨sectorBlock f b h r k t, ?_⟩
  constructor
  · intro x
    cases x with
    | none => exact ⟨b, rfl⟩
    | some a =>
      by_cases e : a = 5
      · exact ⟨f h, .inl ⟨e, rfl⟩⟩
      obtain ⟨i, li, ti⟩ := d.full a e
      exact ⟨f (r i), .inr ⟨i, li, ti, rfl⟩⟩
  · intro x y z p q
    cases x <;> cases y
    · rfl
    · change z = b at p
      rcases q with ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> exact False.elim (s.outside _ (e.symm.trans p))
    · change z = b at q
      rcases p with ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> exact False.elim (s.outside _ (e.symm.trans q))
    · rcases p with ⟨ax, px⟩ | ⟨i, li, ti, px⟩ <;>
        rcases q with ⟨ay, py⟩ | ⟨j, lj, tj, py⟩
      · exact congrArg some (ax.trans ay.symm)
      · exact False.elim (w.outside lj (s.injective (py.symm.trans px)))
      · exact False.elim (w.outside li (s.injective (px.symm.trans py)))
      · have eq := w.injective li lj (s.injective (px.symm.trans py))
        exact congrArg some (ti.symm.trans ((congrArg t eq).trans tj))
  · intro x y z p q
    cases x with
    | none =>
      change y = b at p
      change z = b at q
      subst y; subst z; exact .stay rfl
    | some a =>
      rcases p with ⟨ax, px⟩ | ⟨i, li, ti, px⟩ <;>
        rcases q with ⟨ay, py⟩ | ⟨j, lj, tj, py⟩
      · subst y; subst z; exact .stay (.inl ⟨ax, rfl⟩)
      · exact False.elim (d.bound j (tj.trans ax))
      · exact False.elim (d.bound i (ti.trans ay))
      · subst y; subst z
        by_cases le : i ≤ j
        · exact sectorWalk s w d a li lj ti tj le
        · exact (sectorWalk s w d a lj li tj ti (by omega)).reverse sym
  · exact fun _ _ e => e.2


private theorem Sectors.adj {x y : Fin 6} (d : Sectors k t) (size : 5 ≤ k)
    (nx : x ≠ 5) (ny : y ≠ 5) (e : Wheel5 x y) :
    ∃ i j, i < k ∧ j < k ∧ t i = x ∧ t j = y ∧ RimEdge k i j := by
  unfold Wheel5 at e
  rcases (show x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
      (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) by omega) with p | p | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨n, ln, a, b⟩ := d.step x y p ny
    exact ⟨n, n+1, by omega, ln, a, b, .inl rfl⟩
  · obtain ⟨n, ln, a, b⟩ := d.step y x p nx
    exact ⟨n+1, n, ln, by omega, b, a, .inr (.inl rfl)⟩
  · exact ⟨0, k-1, by omega, by omega, d.start, d.last, by unfold RimEdge; omega⟩
  · exact ⟨k-1, 0, by omega, by omega, d.last, d.start, by unfold RimEdge; omega⟩

private theorem sectorSplit (s : Split H G h f b) (w : WheelOrder H h k r)
    (d : Sectors k t) (size : 5 ≤ k)
    (left : ∃ i j, i < k ∧ j < k ∧ t i ≠ t j ∧ G (f h) (f (r i)) ∧ G (f h) (f (r j)))
    (right : ∃ i j, i < k ∧ j < k ∧ t i ≠ t j ∧ G b (f (r i)) ∧ G b (f (r j))) :
    Split Wheel5 (reducedHub G (sectorBlock f b h r k t)) 5 some none := by
  let B := sectorBlock f b h r k t
  have adjL : ∀ i, i < k → G (f h) (f (r i)) → reducedHub G B (some 5) (some (t i)) := by
    intro i li e
    exact ⟨fun _ _ p _ n _ => False.elim (n (Option.some.inj p.symm)),
      f h, f (r i), .inl ⟨rfl, rfl⟩, .inr ⟨i, li, rfl, rfl⟩, e⟩
  have adjR : ∀ i, i < k → G b (f (r i)) → reducedHub G B none (some (t i)) := by
    intro i li e
    exact ⟨fun _ _ p => (nomatch p),
      b, f (r i), rfl, .inr ⟨i, li, rfl, rfl⟩, e⟩
  constructor
  · exact fun _ _ e => Option.some.inj e
  · intro x p; contradiction
  · intro x; cases x with
    | none => exact .inl rfl
    | some y => exact .inr ⟨y, rfl⟩
  · exact ⟨fun _ _ _ p => (nomatch p), f h, b, .inl ⟨rfl, rfl⟩, rfl, s.edge⟩
  · intro x y nx ny
    constructor
    · intro e
      obtain ⟨i,j,li,lj,ti,tj,rim⟩ := d.adj size nx ny e
      refine ⟨?_, f (r i), f (r j), .inr ⟨i, li, ti, rfl⟩, .inr ⟨j, lj, tj, rfl⟩,
        (s.away (w.outside li) (w.outside lj)).mp ((w.rim li lj).mpr rim)⟩
      intro a b p q _ _
      rw [← Option.some.inj p, ← Option.some.inj q]
      exact e
    · exact fun p => p.1 x y rfl rfl nx ny
  · intro x nx
    constructor
    · intro _
      obtain ⟨i, li, rfl⟩ := d.full x nx
      exact ((s.star (w.outside li)).mp (w.spoke li)).imp (adjL i li) (adjR i li)
    · exact fun _ => ⟨Ne.symm nx, .inl rfl⟩
  · obtain ⟨i, j, li, lj, n, e, f⟩ := left
    exact ⟨_, _, d.bound i, d.bound j, n, adjL i li e, adjL j lj f⟩
  · obtain ⟨i, j, li, lj, n, e, f⟩ := right
    exact ⟨_, _, d.bound i, d.bound j, n, adjR i li e, adjR j lj f⟩

private theorem spokePair (w : WheelOrder H h k r) (p : V)
    (touch : ∃ x y, x ≠ h ∧ y ≠ h ∧ x ≠ y ∧ G p (f x) ∧ G p (f y)) :
    ∃ i j, i < k ∧ j < k ∧ i ≠ j ∧ G p (f (r i)) ∧ G p (f (r j)) := by
  obtain ⟨x, y, nx, ny, ne, px, py⟩ := touch
  obtain ⟨i, li, rfl⟩ := (w.cover x).resolve_left nx
  obtain ⟨j, lj, rfl⟩ := (w.cover y).resolve_left ny
  exact ⟨i, j, li, lj, fun e => ne (congrArg r e), px, py⟩

theorem Split.longHub (s : Split H G h f b) (w : WheelOrder H h k r)
    (size : 5 ≤ k) (sym : Undirected G) : Minor J G := by
  obtain ⟨i, j, li, lj, ij, a, a'⟩ := spokePair (f := f) w (f h) s.left
  obtain ⟨u, v, lu, lv, uv, b₁, b₂⟩ := spokePair (f := f) w b s.right
  obtain ⟨t, d, p, q⟩ := fiveSectors size li lj ij lu lv uv
  have small := sectorSplit s w d size ⟨i, j, li, lj, p, a, a'⟩ ⟨u, v, lu, lv, q, b₁, b₂⟩
  exact (small.wheel5hub (reducedSym _ sym)).trans (sectorModel s w d sym)

theorem Split.hub (s : Split H G h f b) (w : WheelOrder H h k r)
    (und : Undirected H) (loop : Loopless H) (sym : Undirected G)
    (simple : Loopless G) : Minor J G ∨ ∃ g, VertexIso Prism G g := by
  by_cases size : 5 ≤ k
  · exact .inl (s.longHub w size sym)
  have four : k = 4 := by have := w.size; omega
  subst k
  obtain ⟨g, eq, iso⟩ := w.iso4 und loop
  obtain ⟨j, jh, step⟩ := s.reindex iso
  have j4 := iso.injective (jh.trans eq.symm)
  subst j
  exact step.wheel4hub sym simple

end K33e
