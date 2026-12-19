import K33e.Wheel.WheelPure
import K33e.Graph.WheelOrder
import K33e.Weights.Geodesic

/-! The four noncentral fibres of a full K₂,₃ atom occur as four
alternating, contiguous intervals of the directed rim. -/
namespace K33e.Wheel

variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V} {φ : V → Nat}

private def Canonical (φ : V → Nat) := ∀ x, φ x ∈ [0,2,4,5,6]

private theorem cast_length (φ : V → Nat) (x y : V) :
    distance ℝ .k23 φ x y = (d .k23 (φ x) (φ y) : ℝ) := rfl

private theorem zero_label (valid : Canonical φ) {x y : V}
    (e : d .k23 (φ x) (φ y) = 0) : φ x = φ y := by
  have hx := valid x
  have hy := valid y
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  simp only [d] at e
  split at e
  · omega
  split at e <;> omega

private theorem split_length {x y z : V}
    (e : distance ℝ .k23 φ x y = distance ℝ .k23 φ x z + distance ℝ .k23 φ z y) :
    d .k23 (φ x) (φ y) = d .k23 (φ x) (φ z) + d .k23 (φ z) (φ y) := by
  simp only [cast_length] at e
  exact_mod_cast e

private theorem sameWalk (valid : Canonical φ) {x y : V}
    (geo : Geodesic (distance ℝ .k23 φ) G x y) (a : Nat) (hx : φ x = a) (hy : φ y = a) :
    Walk G (fun z => φ z = a) x y := by
  induction geo with
  | stay => exact .stay hx
  | @step x z y e _ eq ih =>
    have zero : d .k23 (φ x) (φ y) = 0 := by rw [hx,hy]; simp [d]
    have sum := split_length eq
    have hz : φ z = a := (zero_label (x := x) (y := z) valid (by omega)).symm.trans hx
    exact .join (.hop hx hz e) (ih hz hy)

private theorem unitEdge (valid : Canonical φ) {x y : V}
    (geo : Geodesic (distance ℝ .k23 φ) G x y)
    (one : d .k23 (φ x) (φ y) = 1) :
    ∃ u v, G u v ∧ φ u = φ x ∧ φ v = φ y := by
  induction geo with
  | stay => simp [d] at one
  | @step x z y e _ eq ih =>
    have sum := split_length eq
    by_cases second : d .k23 (φ z) (φ y) = 0
    · exact ⟨x,z,e,rfl,zero_label valid second⟩
    obtain ⟨u,v,uv,pu,pv⟩ := ih (by omega)
    have zx := zero_label (x := x) (y := z) valid (by omega)
    exact ⟨u,v,uv,pu.trans zx.symm,pv⟩

private theorem cw_next (n : Nat) (l : n < k) :
    (n+1) % k = n+1 ∧ n+1 < k ∨ (n+1) % k = 0 ∧ n+1 = k := by
  by_cases e : n+1 = k
  · exact .inr ⟨by rw [e, Nat.mod_self], e⟩
  · exact .inl ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

private theorem cw_fun (w : WheelOrder G h k r) {x y z : V}
    (a : clockwise r k x y) (b : clockwise r k x z) : y = z := by
  obtain ⟨i,li,rfl,rfl⟩ := a
  obtain ⟨j,lj,e,rfl⟩ := b
  rw [w.injective li lj e]

private theorem cw_inj (w : WheelOrder G h k r) {x y z : V}
    (a : clockwise r k x z) (b : clockwise r k y z) : x = y := by
  obtain ⟨i,li,rfl,rfl⟩ := a
  obtain ⟨j,lj,rfl,e⟩ := b
  have eq := w.injective (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
  have := cw_next i li
  have := cw_next j lj
  have ij : i = j := by omega
  rw [ij]

private theorem cw_dir (w : WheelOrder G h k r) {x y : V} (nx : x ≠ h) (ny : y ≠ h)
    (e : G x y) : clockwise r k x y ∨ clockwise r k y x := by
  obtain ⟨i,li,rfl⟩ := (w.cover x).resolve_left nx
  obtain ⟨j,lj,rfl⟩ := (w.cover y).resolve_left ny
  have pi := cw_next i li
  have pj := cw_next j lj
  rcases (w.rim li lj).mp e with eq|eq|eq|eq
  · exact .inl ⟨i,li,rfl,congrArg r (by omega)⟩
  · exact .inr ⟨j,lj,rfl,congrArg r (by omega)⟩
  · exact .inr ⟨j,lj,rfl,congrArg r (by omega)⟩
  · exact .inl ⟨i,li,rfl,congrArg r (by omega)⟩


/-- Cutting a circular word just after positions i and j separates
those two positions. A single fibre cannot avoid both exit edges. -/
private theorem noTwoExits (w : WheelOrder G h k r) (valid : Canonical φ)
    (geo : Intrinsic (distance ℝ .k23 φ) G) (hub : φ h = 6)
    {i j a : Nat} (li : i < k) (lj : j < k) (lt : i < j) (na : a ≠ 6)
    (pi : φ (r i) = a) (pj : φ (r j) = a)
    (qi : φ (r ((i+1)%k)) ≠ a) (qj : φ (r ((j+1)%k)) ≠ a) : False := by
  let inside := fun x => ∃ n, n < k ∧ i < n ∧ n ≤ j ∧ r n = x
  have membership : ∀ n, n < k → (inside (r n) ↔ i < n ∧ n ≤ j) := by
    intro n ln
    constructor
    · rintro ⟨m,lm,p,q,e⟩
      have eq := w.injective lm ln e
      omega
    · exact fun ⟨p,q⟩ => ⟨n,ln,p,q,rfl⟩
  have forward : ∀ n m, n < k → m < k → φ (r m) = a →
      (n+1=m ∨ (m=0 ∧ n+1=k)) → (inside (r n) ↔ inside (r m)) := by
    intro n m ln lm pm step
    have next := cw_next n ln
    have e : (n+1)%k = m := by omega
    have ne : n ≠ i := by
      intro ni; subst n; exact qi (by rw [e]; exact pm)
    have ne' : n ≠ j := by
      intro nj; subst n; exact qj (by rw [e]; exact pm)
    rw [membership _ ln, membership _ lm]
    omega
  have across : ∀ x y, φ x = a → φ y = a → G x y → (inside x ↔ inside y) := by
    intro x y px py e
    have nh : ∀ z, φ z = a → z ≠ h := by
      intro z p eq; subst z; exact na (p.symm.trans hub)
    obtain ⟨n,ln,rfl⟩ := (w.cover x).resolve_left (nh _ px)
    obtain ⟨m,lm,rfl⟩ := (w.cover y).resolve_left (nh _ py)
    rcases (w.rim ln lm).mp e with s|s|s|s
    · exact forward n m ln lm py (.inl s)
    · exact (forward m n lm ln px (.inl s)).symm
    · exact (forward m n lm ln px (.inr s)).symm
    · exact forward n m ln lm py (.inr s)
  have carry : ∀ x y, Walk G (fun z => φ z = a) x y → (inside x ↔ inside y) := by
    intro x y p
    induction p with
    | stay => exact Iff.rfl
    | hop x y e => exact across _ _ x y e
    | join _ _ h q => exact h.trans q
  have equal := carry _ _ (sameWalk valid (geo _ _) a pi pj)
  rw [membership _ li, membership _ lj] at equal
  omega

private theorem exit_unique (w : WheelOrder G h k r) (valid : Canonical φ)
    (geo : Intrinsic (distance ℝ .k23 φ) G) (hub : φ h = 6)
    {x y z t : V} {a : Nat} (c : clockwise r k x y) (p : clockwise r k z t)
    (na : a ≠ 6) (px : φ x = a) (pz : φ z = a) (ny : φ y ≠ a) (nt : φ t ≠ a) :
    x = z ∧ y = t := by
  obtain ⟨i,li,rfl,rfl⟩ := c
  obtain ⟨j,lj,rfl,rfl⟩ := p
  have ij : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (noTwoExits w valid geo hub li lj lt na px pz ny nt)
    · exact eq
    · exact False.elim (noTwoExits w valid geo hub lj li gt na pz px nt ny)
  subst i; exact ⟨rfl,rfl⟩


private def Cross (φ : V → Nat) (r : Nat → V) (k a b : Nat) :=
  ∃ x y, clockwise r k x y ∧ φ x = a ∧ φ y = b

private def Around (φ : V → Nat) (r : Nat → V) (k a b : Nat) :=
  Cross φ r k 0 a ∧ Cross φ r k a 2 ∧ Cross φ r k 2 b ∧ Cross φ r k b 0

private theorem cyclic (w : WheelOrder G h k r) (valid : Canonical φ)
    (geo : Intrinsic (distance ℝ .k23 φ) G) (hub : φ h = 6)
    (full : ∀ n ∈ [0,2,4,5], ∃ x, φ x = n) :
    Around φ r k 4 5 ∨ Around φ r k 5 4 := by
  have must : ∀ a b, a ∈ [0,2,4,5] → b ∈ [0,2,4,5] → d .k23 a b = 1 →
      Cross φ r k a b ∨ Cross φ r k b a := by
    intro a b pa pb one
    obtain ⟨x,px⟩ := full a pa
    obtain ⟨y,py⟩ := full b pb
    obtain ⟨u,v,e,pu,pv⟩ := unitEdge valid (geo x y) (by rw [px,py]; exact one)
    have hu : u ≠ h := by
      intro eq; subst u
      have := hub.symm.trans (pu.trans px)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pa; omega
    have hv : v ≠ h := by
      intro eq; subst v
      have := hub.symm.trans (pv.trans py)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pb; omega
    rcases cw_dir w hu hv e with cw|cw
    · exact .inl ⟨u,v,cw,pu.trans px,pv.trans py⟩
    · exact .inr ⟨v,u,cw,pv.trans py,pu.trans px⟩
  have fixed : ∀ a b c, a ≠ 6 → a ≠ b → a ≠ c → b ≠ c →
      Cross φ r k a b → Cross φ r k a c → False := by
    rintro a b c na ab ac bc ⟨x,y,cw,px,py⟩ ⟨z,t,d,pz,pt⟩
    have eq := exit_unique w valid geo hub cw d na px pz
      (fun e => ab (e.symm.trans py)) (fun e => ac (e.symm.trans pt))
    exact bc (py.symm.trans ((congrArg φ eq.2).trans pt))
  have uv := must 0 4 (by decide) (by decide) (by decide)
  have va := must 4 2 (by decide) (by decide) (by decide)
  have ab := must 2 5 (by decide) (by decide) (by decide)
  have bu := must 5 0 (by decide) (by decide) (by decide)
  rcases uv with p|p
  · have q := bu.resolve_right (fixed 0 4 5 (by decide) (by decide) (by decide) (by decide) p)
    have t := ab.resolve_right (fixed 5 0 2 (by decide) (by decide) (by decide) (by decide) q)
    have u := va.resolve_right (fixed 2 5 4 (by decide) (by decide) (by decide) (by decide) t)
    exact .inl ⟨p,u,t,q⟩
  · have q := va.resolve_left (fixed 4 0 2 (by decide) (by decide) (by decide) (by decide) p)
    have t := ab.resolve_left (fixed 2 4 5 (by decide) (by decide) (by decide) (by decide) q)
    have u := bu.resolve_left (fixed 5 2 0 (by decide) (by decide) (by decide) (by decide) t)
    exact .inr ⟨u,t,q,p⟩


private theorem representative_distance (i j u v : Nat)
    (p : i = u ∨ (i = 0 ∧ u = 1) ∨ (i = 2 ∧ u = 3))
    (q : j = v ∨ (j = 0 ∧ v = 1) ∨ (j = 2 ∧ v = 3)) :
    d .k23 i j = d .k23 u v := by
  simp only [d]
  split_ifs <;> omega

private theorem forwardLayout (w : WheelOrder G h k r) (φ : V → Nat) (hub : φ h = 6)
    (ok : ∀ x, x ≠ h → φ x ∈ [0,2,4,5]) (valid : Canonical φ)
    (geo : Intrinsic (distance ℝ .k23 φ) G) (around : Around φ r k 4 5) :
    ∃ ψ : V → Nat, distance ℝ .k23 ψ = distance ℝ .k23 φ ∧
      Layout .k23 ψ (fun _ => True) (clockwise r k) ∧ ψ h = 6 ∧
      (∀ x, x ≠ h → ψ x < 6) := by
  classical
  obtain ⟨⟨u,a,c₁,pu,pa⟩,⟨a',v,c₂,pa',pv⟩,⟨v',b,c₃,pv',pb⟩,⟨b',u',c₄,pb',pu'⟩⟩ := around
  let ψ := fun x => if x = u then 1 else if x = v then 3 else φ x
  have ulabel : ψ u = 1 := by simp [ψ]
  have vlabel : ψ v = 3 := by simp [ψ, show v ≠ u by intro e; subst v; omega]
  have validψ : ∀ x, φ x = ψ x ∨ (φ x = 0 ∧ ψ x = 1) ∨ (φ x = 2 ∧ ψ x = 3) := by
    intro x
    by_cases xu : x = u
    · exact .inr (.inl (by subst x; exact ⟨pu,ulabel⟩))
    by_cases xv : x = v
    · exact .inr (.inr (by subst x; exact ⟨pv,vlabel⟩))
    · exact .inl (by simp [ψ,xu,xv])
  have rep : ∀ x, (ψ x = 1 → x = u) ∧ (ψ x = 3 → x = v) := by
    intro x
    have p := valid x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    unfold ψ
    split_ifs <;> grind only
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · funext x y
    rw [cast_length, cast_length, representative_distance _ _ _ _ (validψ x) (validψ y)]
  · constructor
    · intro x
      have p := valid x
      have q := validψ x
      simp only [labels, List.mem_cons, List.not_mem_nil, or_false] at p ⊢
      omega
    · intro x y _ _ nz eq
      have t : ψ x = 1 ∨ ψ x = 3 := by
        simp [correction] at nz
        exact Classical.or_iff_not_imp_left.mpr nz
      rcases t with t|t
      · exact ((rep x).1 t).trans ((rep y).1 (eq.symm.trans t)).symm
      · exact ((rep x).2 t).trans ((rep y).2 (eq.symm.trans t)).symm
    · intro x y cw
      have px : φ x ∈ [0,2,4,5] := by
        obtain ⟨i,l,rfl,_⟩ := cw; exact ok _ (w.outside l)
      have py : φ y ∈ [0,2,4,5] := by
        obtain ⟨i,l,_,rfl⟩ := cw; exact ok _ (w.outside (Nat.mod_lt _ (by omega)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at px py
      have p := validψ x
      have q := validψ y
      have r₁ : ψ x = 1 → φ y = 4 := by
        intro e
        have := (rep x).1 e; subst x
        exact (congrArg φ (cw_fun w cw c₁)).trans pa
      have r₂ : ψ y = 3 → φ x = 4 := by
        intro e
        have := (rep y).2 e; subst y
        exact (congrArg φ (cw_inj w cw c₂)).trans pa'
      have n₁ : φ x = 0 → φ y ≠ 0 → ψ x = 1 ∧ φ y = 4 := by
        intro f g
        have e := exit_unique w valid geo hub cw c₁ (by decide : 0 ≠ 6) f pu g (by omega)
        rw [e.1,e.2]; exact ⟨ulabel,pa⟩
      have n₂ : φ x = 4 → φ y ≠ 4 → ψ y = 3 ∧ φ y = 2 := by
        intro f g
        have e := exit_unique w valid geo hub cw c₂ (by decide : 4 ≠ 6) f pa' g (by omega)
        rw [e.2]; exact ⟨vlabel,pv⟩
      have n₃ : φ x = 2 → φ y ≠ 2 → φ y = 5 := by
        intro f g
        have e := exit_unique w valid geo hub cw c₃ (by decide : 2 ≠ 6) f pv' g (by omega)
        rw [e.2]; exact pb
      have n₄ : φ x = 5 → φ y ≠ 5 → φ y = 0 := by
        intro f g
        have e := exit_unique w valid geo hub cw c₄ (by decide : 5 ≠ 6) f pb' g (by omega)
        rw [e.2]; exact pu'
      simp only [rim, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      grind only
  · have := validψ h; omega
  · intro x nx
    have := validψ x
    have p := ok x nx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p; omega


private def swap45 (i : Nat) := if i = 4 then 5 else if i = 5 then 4 else i

private theorem swap_distance (i j : Nat) : d .k23 (swap45 i) (swap45 j) = d .k23 i j := by
  have below : ∀ n, swap45 n < 4 ↔ n < 4 := by
    intro n; unfold swap45; split_ifs <;> omega
  have same : ∀ n, n < 4 → swap45 n = n := by
    intro n h; unfold swap45; split_ifs <;> omega
  have inv : ∀ n, swap45 (swap45 n) = n := by
    intro n; unfold swap45; split_ifs <;> omega
  have eq : swap45 i = swap45 j ↔ i = j :=
    ⟨fun e => (inv i).symm.trans ((congrArg swap45 e).trans (inv j)), congrArg swap45⟩
  simp only [d, below, eq]
  by_cases p : i < 4 <;> by_cases q : j < 4
  · rw [same i p, same j q]
  · simp [q]
  · simp [p]
  · simp [p]

theorem k23_layout (w : WheelOrder G h k r) (φ : V → Nat) (hub : φ h = 6)
    (ok : ∀ x, x ≠ h → φ x ∈ [0,2,4,5])
    (full : ∀ n ∈ [0,2,4,5], ∃ x, φ x = n)
    (geo : Intrinsic (distance ℝ .k23 φ) G) :
    ∃ ψ : V → Nat, distance ℝ .k23 ψ = distance ℝ .k23 φ ∧
      Layout .k23 ψ (fun _ => True) (clockwise r k) ∧ ψ h = 6 ∧
      (∀ x, x ≠ h → ψ x < 6) := by
  have canon : ∀ f : V → Nat, f h = 6 → (∀ x, x ≠ h → f x ∈ [0,2,4,5]) → Canonical f := by
    intro f e p x
    by_cases xh : x = h
    · subst x; rw [e]; decide
    have t := p x xh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at t ⊢
    grind only
  have valid := canon φ hub ok
  rcases cyclic w valid geo hub full with normal|rev
  · exact forwardLayout w φ hub ok valid geo normal
  let τ := fun x => swap45 (φ x)
  have hτ : τ h = 6 := by unfold τ; rw [hub]; rfl
  have okτ : ∀ x, x ≠ h → τ x ∈ [0,2,4,5] := by
    intro x nx
    have p := ok x nx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p ⊢
    unfold τ swap45
    split_ifs <;> omega
  have eq : distance ℝ .k23 τ = distance ℝ .k23 φ := by
    funext x y
    rw [cast_length, cast_length]
    unfold τ
    rw [swap_distance]
  have swap : ∀ i j, Cross φ r k i j → Cross τ r k (swap45 i) (swap45 j) := by
    rintro i j ⟨x,y,c,p,q⟩
    exact ⟨x,y,c,congrArg swap45 p,congrArg swap45 q⟩
  have normal : Around τ r k 4 5 :=
    ⟨swap _ _ rev.1, swap _ _ rev.2.1, swap _ _ rev.2.2.1, swap _ _ rev.2.2.2⟩
  obtain ⟨ψ, e, rest⟩ := forwardLayout w τ hτ okτ (canon _ hτ okτ) (by rw [eq]; exact geo) normal
  exact ⟨ψ,e.trans eq,rest⟩

end K33e.Wheel
