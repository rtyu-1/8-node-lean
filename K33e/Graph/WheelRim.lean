import K33e.Graph.WheelOrder

/-! If a rim vertex is split, the two new vertices must partition the
two rim neighbours and both retain their spoke. Any other distribution
supplies a model of the two opposite subdivided edges of K₄. -/
namespace K33e
universe u v
variable {I : Type u} {V : Type v} {H : Graph I} {G : Graph V}
  {h : I} {k : Nat} {r : Nat → I} {f : I → V} {b : V}

private theorem rimObstruction (sym : Undirected G) (p q z a b : V) (D : V → Prop)
    (pq : p ≠ q) (pz : p ≠ z) (pa : p ≠ a) (pb : p ≠ b)
    (qz : q ≠ z) (qa : q ≠ a) (qb : q ≠ b) (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b)
    (outside : ∀ x, D x → x ≠ p ∧ x ≠ q ∧ x ≠ z ∧ x ≠ a ∧ x ≠ b)
    (edges : G p z ∧ G q z ∧ G p a ∧ G q a ∧ G z b ∧ G a b)
    (path : Ear G p q D) : Minor J G := by
  let corner (s i : Bool) := if s then (if i then p else q) else (if i then z else a)
  let R := fun (s : Bool) (x : V) => if s then D x else x = b
  apply oppositeEars_J sym corner R
  · intro s i t j e
    cases s <;> cases i <;> cases t <;> cases j <;> simp [corner] at e ⊢ <;> grind
  · intro s t i e
    cases s with
    | false => cases t <;> cases i <;> simp [R,corner] at e <;> contradiction
    | true =>
      obtain ⟨u,v,w,x,_⟩ := outside _ e
      cases t <;> cases i <;> simp [corner] at u v w x
  · intro s t x u v
    cases s <;> cases t
    · rfl
    · exact False.elim ((outside _ v).2.2.2.2 u)
    · exact False.elim ((outside _ u).2.2.2.2 v)
    · rfl
  · intro i j; cases i <;> cases j
    · exact edges.2.2.2.1
    · exact edges.2.1
    · exact edges.2.2.1
    · exact edges.1
  · intro s
    cases s with
    | true => exact path
    | false =>
      refine ⟨?_, ⟨b,rfl,edges.2.2.2.2.1⟩, ⟨b,rfl,edges.2.2.2.2.2⟩⟩
      intro x y u v
      change x = b at u
      change y = b at v
      subst x; subst y; exact .stay rfl

private def Inner (f : I → V) (r : Nat → I) (k : Nat) (x : V) :=
  ∃ i, 2 ≤ i ∧ i + 1 < k ∧ x = f (r i)

private theorem innerEar (w : WheelOrder H h k r) (s : Split H G (r 0) f b)
    (sym : Undirected G) : Ear G (f (r 1)) (f (r (k-1))) (Inner f r k) := by
  have size := w.size
  have step : ∀ i, 1 ≤ i → i+1 < k → G (f (r i)) (f (r (i+1))) := by
    intro i lo hi
    have neq : ∀ n, 1 ≤ n → n < k → r n ≠ r 0 :=
      fun _ l u e => by have := w.injective u (by omega) e; omega
    exact (s.away (neq i lo (by omega)) (neq (i+1) (by omega) hi)).mp
      ((w.rim (by omega) hi).mpr (.inl rfl))
  have walk : ∀ i j, 2 ≤ i → i ≤ j → j+1 < k →
      Walk G (Inner f r k) (f (r i)) (f (r j)) := by
    intro i j lo le hi
    exact walkInterval (fun n => f (r n)) le
      (fun n _ _ => ⟨n, by omega, by omega, rfl⟩)
      (fun n _ _ => step n (by omega) (by omega))
  constructor
  · rintro x y ⟨i,li,hi,rfl⟩ ⟨j,lj,hj,rfl⟩
    by_cases le : i ≤ j
    · exact walk i j li le hj
    · exact (walk j i lj (by omega) hi).reverse sym
  · exact ⟨_, ⟨2, by omega, by omega, rfl⟩, step 1 (by omega) (by omega)⟩
  · refine ⟨_, ⟨k-2, by omega, by omega, rfl⟩, ?_⟩
    have e := step (k-2) (by omega) (by omega)
    rw [show k-2+1 = k-1 by omega] at e
    exact sym e


theorem Split.swap {i : I} (s : Split H G i f b) (sym : Undirected G) :
    ∃ g, Split H G i g (f i) ∧ g i = b ∧ ∀ x, x ≠ i → g x = f x := by
  classical
  let g := fun x => if x = i then b else f x
  have atI : g i = b := by simp [g]
  have away : ∀ x, x ≠ i → g x = f x := by intro x nx; simp [g,nx]
  refine ⟨g, ?_, atI, away⟩
  constructor
  · intro x y e
    by_cases nx : x = i <;> by_cases ny : y = i
    · exact nx.trans ny.symm
    · rw [nx, atI, away y ny] at e
      exact False.elim (s.outside _ e.symm)
    · rw [ny, atI, away x nx] at e
      exact False.elim (s.outside _ e)
    · rw [away x nx, away y ny] at e
      exact s.injective e
  · intro x p
    by_cases nx : x = i
    · rw [nx, atI] at p; exact s.outside _ p.symm
    · rw [away x nx] at p; exact nx (s.injective p)
  · intro x
    rcases s.cover x with eq | ⟨y, rfl⟩
    · exact .inr ⟨i, atI.trans eq.symm⟩
    by_cases h : y = i
    · exact .inl (congrArg f h)
    · exact .inr ⟨y, away y h⟩
  · rw [atI]; exact sym s.edge
  · intro x y nx ny; rw [away _ nx, away _ ny]; exact s.away nx ny
  · intro x nx; rw [away _ nx, atI]; exact (s.star nx).trans or_comm
  · obtain ⟨x,y,nx,ny,n,e,d⟩ := s.right
    refine ⟨x, y, nx, ny, n, ?_⟩; rw [atI, away _ nx, away _ ny]; exact ⟨e,d⟩
  · obtain ⟨x,y,nx,ny,n,e,d⟩ := s.left
    refine ⟨x, y, nx, ny, n, ?_⟩; rw [away _ nx, away _ ny]; exact ⟨e,d⟩

private theorem noFork (w : WheelOrder H h k r) (s : Split H G (r 0) f b)
    (sym : Undirected G) (free : JFree G) :
    ¬ (G (f (r 0)) (f (r 1)) ∧ G (f (r 0)) (f (r (k-1))) ∧ G b (f h)) := by
  have size := w.size
  have avoid : ∀ i, i < k → f (r i) ≠ f h := fun _ l e => w.outside l (s.injective e)
  have diff : ∀ i j, i < k → j < k → i ≠ j → f (r i) ≠ f (r j) :=
    fun _ _ li lj n e => n (w.injective li lj (s.injective e))
  have spoke : ∀ i, 1 ≤ i → i < k → G (f (r i)) (f h) := by
    intro i l u
    have nh := Ne.symm (w.outside (by omega : 0 < k))
    have ni : r i ≠ r 0 := fun k => diff i 0 u (by omega) (by omega) (congrArg f k)
    exact sym ((s.away nh ni).mp (w.spoke u))
  rintro ⟨a,c,d⟩
  apply free
  apply rimObstruction sym (f (r 1)) (f (r (k-1))) (f h) (f (r 0)) b (Inner f r k)
    (diff _ _ (by omega) (by omega) (by omega)) (avoid _ (by omega))
    (diff _ _ (by omega) (by omega) (by omega)) (s.outside _)
    (avoid _ (by omega)) (diff _ _ (by omega) (by omega) (by omega)) (s.outside _)
    (Ne.symm (avoid _ (by omega))) (s.outside _) (s.outside _) _
    ⟨spoke _ (by omega) (by omega), spoke _ (by omega) (by omega), sym a, sym c,
      sym d, s.edge⟩ (innerEar w s sym)
  rintro x ⟨i,l,u,rfl⟩
  exact ⟨diff _ _ (by omega) (by omega) (by omega),
    diff _ _ (by omega) (by omega) (by omega), avoid _ (by omega),
    diff _ _ (by omega) (by omega) (by omega), s.outside _⟩

private theorem nearPair (w : WheelOrder H h k r) (s : Split H G (r 0) f b) :
    (G (f (r 0)) (f h) ∧ G (f (r 0)) (f (r 1))) ∨
    (G (f (r 0)) (f h) ∧ G (f (r 0)) (f (r (k-1)))) ∨
    (G (f (r 0)) (f (r 1)) ∧ G (f (r 0)) (f (r (k-1)))) := by
  obtain ⟨x,y,nx,ny,n,e,d⟩ := s.left
  have ax := w.near ((s.star nx).mpr (.inl e))
  have ay := w.near ((s.star ny).mpr (.inl d))
  grind only


private theorem insertRim (w : WheelOrder H h k r) (s : Split H G (r 0) f b)
    (sym : Undirected G) (simple : Loopless G)
    (ah : G (f (r 0)) (f h)) (bh : G b (f h))
    (aq : G (f (r 0)) (f (r (k-1)))) (ap : ¬ G (f (r 0)) (f (r 1)))
    (bp : G b (f (r 1))) (bq : ¬ G b (f (r (k-1)))) : IsWheel G := by
  have size := w.size
  have nr : ∀ j, 1 ≤ j → j < k → r j ≠ r 0 := by
    intro j lo hi e; have := w.injective hi (by omega) e; omega
  have nh := Ne.symm (w.outside (by omega : 0 < k))
  have A : ∀ j, 1 ≤ j → j < k → (G (f (r 0)) (f (r j)) ↔ j+1=k) := by
    intro j l u
    constructor
    · intro e
      have h := (w.rim (by omega) u).mp ((s.star (nr j l u)).mpr (.inl e))
      have ne : j ≠ 1 := fun h => ap (h ▸ e)
      unfold RimEdge at h
      omega
    · intro e; rw [show j = k-1 by omega]; exact aq
  have B : ∀ j, 1 ≤ j → j < k → (G b (f (r j)) ↔ j=1) := by
    intro j l u
    constructor
    · intro e
      have h := (w.rim (by omega) u).mp ((s.star (nr j l u)).mpr (.inr e))
      have ne : j ≠ k-1 := fun h => bq (h ▸ e)
      unfold RimEdge at h
      omega
    · intro e; rw [e]; exact bp
  let t := fun i : Nat => if i = 0 then f (r 0) else if i = 1 then b else f (r (i-1))
  have at0 : t 0 = f (r 0) := rfl
  have at1 : t 1 = b := rfl
  have later : ∀ i, 2 ≤ i → t i = f (r (i-1)) := by
    intro i l; simp [t, show i ≠ 0 by omega, show i ≠ 1 by omega]
  refine ⟨f h, k+1, t, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i li e
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | l
    · exact nh (s.injective e.symm)
    · exact s.outside _ e.symm
    · rw [later _ l] at e
      exact w.outside (by omega : i-1 < k) (s.injective e)
  · intro i j li lj e
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | l <;>
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | m
    · rfl
    · exact False.elim (s.outside _ e)
    · rw [later _ m, at0] at e
      exact False.elim (nr _ (by omega) (by omega) (s.injective e.symm))
    · exact False.elim (s.outside _ e.symm)
    · rfl
    · rw [later _ m, at1] at e
      exact False.elim (s.outside _ e.symm)
    · rw [later _ l, at0] at e
      exact False.elim (nr _ (by omega) (by omega) (s.injective e))
    · rw [later _ l, at1] at e
      exact False.elim (s.outside _ e)
    · rw [later _ l, later _ m] at e
      have := w.injective (by omega) (by omega) (s.injective e)
      omega
  · intro x
    rcases s.cover x with e | ⟨y,rfl⟩
    · exact .inr ⟨1, by omega, e.symm⟩
    rcases w.cover y with e | ⟨i,l,rfl⟩
    · exact .inl (congrArg f e)
    by_cases p : i = 0
    · subst i; exact .inr ⟨0, by omega, rfl⟩
    · exact .inr ⟨i+1, by omega, by rw [later _ (by omega), Nat.add_sub_cancel]⟩
  · intro i li
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | l
    · exact sym ah
    · exact sym bh
    · rw [later _ l]
      exact (s.away nh (nr _ (by omega) (by omega))).mp (w.spoke (by omega))
  · intro i j li lj
    have flip : ∀ x y, G x y ↔ G y x := fun _ _ => ⟨fun e => sym e, fun e => sym e⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | l <;>
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | m
    · exact ⟨fun e => False.elim (simple _ e), by unfold RimEdge; intro; omega⟩
    · exact ⟨fun _ => .inl rfl, fun _ => s.edge⟩
    · rw [at0, later _ m, A _ (by omega) (by omega)]; unfold RimEdge; omega
    · exact ⟨fun _ => .inr (.inl rfl), fun _ => sym s.edge⟩
    · exact ⟨fun e => False.elim (simple _ e), by unfold RimEdge; intro; omega⟩
    · rw [at1, later _ m, B _ (by omega) (by omega)]; unfold RimEdge; omega
    · rw [flip, at0, later _ l, A _ (by omega) (by omega)]; unfold RimEdge; omega
    · rw [flip, at1, later _ l, B _ (by omega) (by omega)]; unfold RimEdge; omega
    · rw [later _ l, later _ m, ← s.away (nr _ (by omega) (by omega))
        (nr _ (by omega) (by omega)), w.rim (by omega) (by omega)]
      unfold RimEdge; omega


theorem Split.rim (w : WheelOrder H h k r) (s : Split H G (r 0) f b)
    (und : Undirected H) (sym : Undirected G) (simple : Loopless G) (free : JFree G) :
    IsWheel G := by
  obtain ⟨g, s', at0, away⟩ := s.swap sym
  have size := w.size
  have np : r 1 ≠ r 0 := by
    intro e; have := w.injective (by omega) (by omega) e; omega
  have nq : r (k-1) ≠ r 0 := by
    intro e; have := w.injective (by omega) (by omega) e; omega
  have nh := Ne.symm (w.outside (by omega : 0 < k))
  have A := nearPair w s
  have B := nearPair w s'
  have notA := noFork w s sym free
  have notB := noFork w s' sym free
  rw [at0, away _ np, away _ nq, away _ nh] at B notB
  have hEdge := (s.star nh).mp (und (w.spoke (by omega)))
  have pEdge := (s.star np).mp ((w.rim (by omega) (by omega)).mpr (.inl rfl))
  have qEdge := (s.star nq).mp ((w.rim (by omega) (by omega)).mpr (by unfold RimEdge; omega))
  by_cases aq : G (f (r 0)) (f (r (k-1)))
  · exact insertRim w s sym simple (by grind only) (by grind only) aq
      (by grind only) (by grind only) (by grind only)
  · apply insertRim w s' sym simple <;> simp only [at0, away _ np, away _ nq, away _ nh] <;>
      grind only

end K33e
