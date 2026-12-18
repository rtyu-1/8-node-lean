import Foundations.InputOutput

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-!
# Two disjoint cuts

A walk alternates the two colors in the contracted graph. Parity below
is expressed as iteration of Boolean negation instead of reduction
modulo two. All distances count hops and all costs are repeated sums.
-/
namespace NCC41.ZeroLayers
open Lean.Grind Std NCC41.ZeroRecovery
open AddCommMonoid AddCommGroup

theorem colorRule (a b c d : Bool) (disjoint : ¬ (a ≠ b ∧ c ≠ d)) :
    ((a != c) ≠ (b != d)) ↔ (a ≠ b ∨ c ≠ d) := by
  revert disjoint
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bipartite {E : Nat → Nat → Prop} (a b : Nat → Bool)
    (disjoint : ∀ x y, E x y → ¬ (a x ≠ a y ∧ b x ≠ b y))
    (survives : ∀ x y, E x y → a x ≠ a y ∨ b x ≠ b y) :
    ∀ x y, E x y → (a x != b x) ≠ (a y != b y) := by
  intro x y edge
  exact (colorRule _ _ _ _ (disjoint x y edge)).mpr (survives x y edge)

inductive Walk (E : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | here (x) : Walk E x x 0
  | step {x y z n} : E x y → Walk E y z n → Walk E x z (n+1)

def turn : Nat → Bool → Bool
  | 0, c => c
  | n+1, c => turn n (!c)

private theorem flipEdge {x y : Bool} (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y
  · exact False.elim (h rfl)
  · rfl
  · rfl
  · exact False.elim (h rfl)

theorem parity {E : Nat → Nat → Prop} {f : Nat → Bool}
    (proper : ∀ x y, E x y → f x ≠ f y) {x y n : Nat} (w : Walk E x y n) :
    turn n (f x) = f y := by
  induction w with
  | here => rfl
  | @step x y z n edge _ ih =>
    change turn n (!(f x)) = f z
    rw [flipEdge (proper x y edge),ih]

structure Demand (M : Type) where
  x : Nat
  y : Nat
  dist : Nat
  rate : M

variable {M : Type}

structure Geometry (i : Demand M) (depth : Nat) : Prop where
  first : i.x ≤ depth
  last : i.y ≤ depth
  pos : 0 < i.dist
  upper : i.dist ≤ i.x + i.y
  left : i.x ≤ i.y + i.dist
  right : i.y ≤ i.x + i.dist
  even : ∃ c, turn i.dist (turn i.x c) = turn i.y c
  anchor : 2 < i.dist → i.x = 0 ∨ i.y = 0

theorem rootParity {E : Nat → Nat → Prop} {f : Nat → Bool}
    (proper : ∀ x y, E x y → f x ≠ f y) {v s t x y d : Nat}
    (a : Walk E v s x) (b : Walk E v t y) (c : Walk E s t d) :
    turn d (turn x (f v)) = turn y (f v) := by
  rw [parity proper a,parity proper b,parity proper c]

theorem geometryOfCuts {E : Nat → Nat → Prop} (a b : Nat → Bool)
    (disjoint : ∀ x y, E x y → ¬ (a x ≠ a y ∧ b x ≠ b y))
    (survives : ∀ x y, E x y → a x ≠ a y ∨ b x ≠ b y)
    {i : Demand M} {v z s t k : Nat}
    (vx : Walk E v s i.x) (vy : Walk E v t i.y) (st : Walk E s t i.dist)
    (depthX : i.x ≤ k) (depthY : i.y ≤ k) (pos : 0 < i.dist)
    (tri : i.dist ≤ i.x + i.y) (tx : i.x ≤ i.y + i.dist)
    (ty : i.y ≤ i.x + i.dist)
    (long : 2 < i.dist → (s = v ∧ t = z) ∨ (s = z ∧ t = v))
    (zeroX : s = v → i.x = 0) (zeroY : t = v → i.y = 0) : Geometry i k := by
  have proper : ∀ x y, E x y → (a x != b x) ≠ (a y != b y) :=
    bipartite a b disjoint survives
  refine ⟨depthX,depthY,pos,tri,tx,ty,
    ⟨_,rootParity (f := fun x => a x != b x) proper vx vy st⟩,?_⟩
  intro far
  cases long far with
  | inl l => exact Or.inl (zeroX l.1)
  | inr r => exact Or.inr (zeroY r.2)

def ticks (x y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ticks x y k + (if x ≤ k ∧ k < y then 1 else 0)

theorem tickZero (x y k : Nat) (h : y ≤ x) : ticks x y k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have neg : ¬ (x ≤ k ∧ k < y) := fun t => Nat.not_lt_of_ge (Nat.le_trans h t.1) t.2
    rw [ticks,ih,if_neg neg]

private theorem tickMore (x y z k : Nat) (a : k ≤ y) (b : k ≤ z) :
    ticks x y k = ticks x z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ticks,ticks,ih (Nat.le_of_lt a) (Nat.le_of_lt b)]
    change k < y at a
    change k < z at b
    cases Nat.le_total x k with
    | inl h => rw [if_pos (And.intro h a),if_pos (And.intro h b)]
    | inr h =>
      cases Nat.lt_or_eq_of_le h with
      | inl lt =>
        rw [if_neg (fun t => Nat.not_le_of_gt lt t.1),if_neg (fun t => Nat.not_le_of_gt lt t.1)]
      | inr eq =>
        cases eq
        rw [if_pos (And.intro (Nat.le_refl _) a),if_pos (And.intro (Nat.le_refl _) b)]

theorem tickCount {x y k : Nat} (xy : x ≤ y) (yk : y ≤ k) :
    x + ticks x y k = y := by
  induction k generalizing y with
  | zero =>
    rw [Nat.eq_zero_of_le_zero (Nat.le_trans xy yk),Nat.eq_zero_of_le_zero yk]
    rfl
  | succ k ih =>
    cases Nat.lt_or_eq_of_le yk with
    | inl earlier =>
      have le := Nat.le_of_lt_succ earlier
      have neg : ¬ (x ≤ k ∧ k < y) := fun t => Nat.not_lt_of_ge le t.2
      rw [ticks,if_neg neg,Nat.add_zero,ih xy le]
    | inr eq =>
      cases eq
      cases Nat.lt_or_eq_of_le xy with
      | inl lt =>
        have le := Nat.le_of_lt_succ lt
        rw [ticks,if_pos (And.intro le (Nat.lt_succ_self k)),
          tickMore x (k+1) k k (Nat.le_succ k) (Nat.le_refl k),
          ← Nat.add_assoc,ih le (Nat.le_refl k)]
      | inr same =>
        rw [same,tickZero _ _ _ (Nat.le_refl _)]

def count (i : Demand M) (k : Nat) := ticks i.x i.y k + ticks i.y i.x k

private theorem cancelNat (x : Nat) {a b : Nat} (h : x+a ≤ x+b) : a ≤ b := by
  induction x with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ x ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem turnSucc (n : Nat) (c : Bool) : turn (n+1) c = !(turn n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (!c)

private theorem turnTwice (c : Bool) : turn 2 c = c := by cases c <;> rfl

private theorem diffTurn (c : Bool) : (!c) ≠ c := by
  cases c <;> intro h <;> cases h

private theorem smallGap {x y d n : Nat} (positive : 0 < d)
    (limit : d ≤ 2) (lower : y ≤ x+d) (levels : x + n = y)
    (par : ∃ c, turn d (turn x c) = turn y c) :
    d = n + (if x = y then 2 else 0) := by
  obtain ⟨c,hc⟩ := par
  have nd : n ≤ d := cancelNat x (by rw [levels]; exact lower)
  cases Nat.decEq x y with
  | isTrue same =>
    have n0 : n = 0 := Nat.eq_zero_of_le_zero (cancelNat x (by rw [levels,same]; exact Nat.le_refl _))
    rw [n0,if_pos same]
    cases Nat.lt_or_eq_of_le limit with
    | inr eq => exact eq
    | inl lt =>
      have d1 : d = 1 := Nat.le_antisymm (Nat.le_of_lt_succ lt) positive
      rw [d1,same] at hc
      exact False.elim (diffTurn _ hc)
  | isFalse diff =>
    rw [if_neg diff,Nat.add_zero]
    have nn : 0 < n := by
      cases Nat.lt_or_eq_of_le (Nat.zero_le n) with
      | inl h => exact h
      | inr eq =>
        rw [← eq] at levels
        exact False.elim (diff levels)
    cases Nat.lt_or_eq_of_le nd with
    | inr eq => exact eq.symm
    | inl lt =>
      have n1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt limit)) nn
      rw [n1] at lt levels
      have d2 : d = 2 := Nat.le_antisymm limit lt
      rw [d2,turnTwice,← levels,turnSucc] at hc
      exact False.elim (diffTurn _ hc.symm)


private theorem turnBack (n : Nat) (c : Bool) : turn n (turn n c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turnSucc n c,turnSucc]
    have flip : turn n (!(turn n c)) = !(turn n (turn n c)) := turnSucc n (turn n c)
    rw [flip,ih]
    cases c <;> rfl

private theorem gap {x y d n : Nat} (positive : 0 < d)
    (upper : d ≤ x+y) (lower : y ≤ x+d) (levels : x+n=y)
    (par : ∃ c, turn d (turn x c) = turn y c)
    (anchor : 2 < d → x = 0 ∨ y = 0) :
    d = n + (if x = y then 2 else 0) := by
  cases Nat.lt_or_ge 2 d with
  | inr le => exact smallGap positive le lower levels par
  | inl far =>
    have x0 : x = 0 := by
      cases anchor far with
      | inl h => exact h
      | inr h =>
        have hxy : x ≤ y := by rw [← levels]; exact Nat.le_add_right _ _
        rw [h] at hxy
        exact Nat.eq_zero_of_le_zero hxy
    rw [x0,Nat.zero_add] at upper lower levels
    have ne : x ≠ y := by
      intro eq
      rw [← eq,x0] at upper
      exact Nat.not_le_of_gt positive upper
    rw [if_neg ne,levels]
    exact Nat.le_antisymm upper lower

theorem layerDistance {i : Demand M} {k : Nat} (g : Geometry i k) :
    i.dist = count i k + (if i.x = i.y then 2 else 0) := by
  unfold count
  cases Nat.le_total i.x i.y with
  | inl xy =>
    rw [tickZero i.y i.x k xy,Nat.add_zero]
    exact gap g.pos g.upper g.right (tickCount xy g.last) g.even g.anchor
  | inr yx =>
    rw [tickZero i.x i.y k yx,Nat.zero_add]
    have par : ∃ c, turn i.dist (turn i.y c) = turn i.x c := by
      obtain ⟨c,h⟩ := g.even
      exact ⟨c,by rw [← h,turnBack]⟩
    have swap : (if i.x = i.y then 2 else 0) = (if i.y = i.x then 2 else 0) := by
      cases Nat.decEq i.x i.y with
      | isTrue h => rw [if_pos h,if_pos h.symm]
      | isFalse h => rw [if_neg h,if_neg (Ne.symm h)]
    rw [swap]
    exact gap g.pos (by rw [Nat.add_comm i.y]; exact g.upper)
      g.left (tickCount yx g.first) par (fun far => (g.anchor far).symm)

variable [AddCommGroup M]

def times (x : M) : Nat → M
  | 0 => 0
  | n+1 => times x n + x

def crossCost (d : List (Demand M)) (k : Nat) : M :=
  (d.map fun i => times i.rate (count i k)).sum

def separated (d : List (Demand M)) (k : Nat) : M :=
  (d.map fun i => if (i.x ≤ k ∧ k < i.y) ∨ (i.y ≤ k ∧ k < i.x)
    then i.rate else 0).sum

def localCost (d : List (Demand M)) : M :=
  (d.map fun i => if i.x = i.y then i.rate else 0).sum

def distanceCost (d : List (Demand M)) : M :=
  (d.map fun i => times i.rate i.dist).sum

private theorem oneStep (i : Demand M) (k : Nat) :
    times i.rate (count i (k+1)) = times i.rate (count i k) +
      (if (i.x ≤ k ∧ k < i.y) ∨ (i.y ≤ k ∧ k < i.x) then i.rate else 0) := by
  unfold count
  rw [ticks,ticks]
  cases (inferInstance : Decidable (i.x ≤ k ∧ k < i.y)) with
  | isTrue h =>
    have n : ¬ (i.y ≤ k ∧ k < i.x) := fun t => Nat.not_lt_of_ge h.1 t.2
    rw [if_pos h,if_neg n,if_pos (Or.inl h),Nat.add_zero, Nat.add_assoc,
      Nat.add_comm 1,← Nat.add_assoc]
    rfl
  | isFalse n =>
    cases (inferInstance : Decidable (i.y ≤ k ∧ k < i.x)) with
    | isTrue h =>
      rw [if_neg n,if_pos h,if_pos (Or.inr h),Nat.add_zero,← Nat.add_assoc]
      rfl
    | isFalse m =>
      have none : ¬ ((i.x ≤ k ∧ k < i.y) ∨ (i.y ≤ k ∧ k < i.x)) :=
        fun h => h.elim n m
      rw [if_neg n,if_neg m,if_neg none,Nat.add_zero,Nat.add_zero,AddCommMonoid.add_zero]

private theorem shuffle (a b c d : M) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_left_comm b c, ← add_assoc]

theorem crossStep (d : List (Demand M)) (k : Nat) :
    crossCost d (k+1) = crossCost d k + separated d k := by
  induction d with
  | nil => exact (add_zero _).symm
  | cons i d ih =>
    let t := if (i.x ≤ k ∧ k < i.y) ∨ (i.y ≤ k ∧ k < i.x) then i.rate else 0
    change times i.rate (count i (k+1)) + crossCost d (k+1) =
      times i.rate (count i k) + crossCost d k + (t + separated d k)
    rw [oneStep,ih,shuffle]

theorem crossZero (d : List (Demand M)) : crossCost d 0 = 0 := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    change (0 : M) + crossCost d 0 = 0
    rw [ih,add_zero]

theorem costSplit (d : List (Demand M)) (k : Nat)
    (geom : ∀ i ∈ d, Geometry i k) :
    distanceCost d = crossCost d k + localCost d + localCost d := by
  induction d with
  | nil =>
    change (0 : M) = 0 + 0 + 0
    rw [add_zero,add_zero]
  | cons i d ih =>
    let w := if i.x = i.y then i.rate else 0
    have head : times i.rate i.dist = times i.rate (count i k) + w + w := by
      unfold w
      rw [layerDistance (geom i List.mem_cons_self)]
      cases Nat.decEq i.x i.y with
      | isTrue h => rw [if_pos h,if_pos h]; rfl
      | isFalse h => rw [if_neg h,if_neg h,Nat.add_zero,add_zero,add_zero]
    have tail := ih (fun j hj => geom j (List.mem_cons_of_mem _ hj))
    change times i.rate i.dist + distanceCost d =
      times i.rate (count i k) + crossCost d k + (w + localCost d) + (w + localCost d)
    rw [head,tail,shuffle _ w (_ + _),shuffle (times _ _) w]


private theorem cancelR {x y : M} (a : M) (eq : x + a = y + a) : x = y := by
  have h := congrArg (fun z => z - a) eq
  change x + a - a = y + a - a at h
  rw [add_sub_cancel,add_sub_cancel] at h
  exact h

private theorem cancelL {x y : M} (a : M) (eq : a + x = a + y) : x = y := by
  rw [add_comm a x,add_comm a y] at eq
  exact cancelR a eq

private theorem transfer {A B C D E F : M} (h : A+B=C+D) (h' : A+E=F+D) :
    E-B = F-C := by
  apply cancelR B
  rw [sub_add_cancel]
  apply cancelR C
  rw [add_assoc (F-C),add_comm B C,← add_assoc (F-C),sub_add_cancel]
  apply cancelL A
  rw [← add_assoc A E,h',add_assoc F D C,add_comm D C,← h,add_left_comm F A]

variable [LE M] [IsLinearOrder M] [OrderedAdd M] {H : Mask → M}

private theorem plus {a b c d : M} (left : a ≤ b) (right : c ≤ d) :
    a+c ≤ b+d :=
  le_trans ((OrderedAdd.add_le_left_iff c).mp left) (addL b right)

private theorem observed (laws : Laws H) {v r : Mask}
    (hr : H (join v r) = H v) (y : Mask) :
    ZeroRecovery.cond H y v ≤ ZeroRecovery.cond H y r := by
  have h := laws.diminish y r v
  have e := extend laws hr y
  rw [join_swap v y r] at e
  unfold ZeroRecovery.cond at h
  rw [join_comm r v,e,hr] at h
  exact h

/-- For a send across a cut, the other party's private input contributes
no additional information after the preceding cut transcript is known. -/
theorem cutReceipt (laws : Laws H) {p a b y : Mask} (h : Split H p a b)
    (send : H (join (join p a) y) = H (join p a)) :
    ZeroRecovery.cond H y (join p b) = ZeroRecovery.cond H y p := by
  have post := h.send laws send
  unfold Split at h post
  have ha : H (join (join p y) a) = H (join p a) := by
    rw [join_swap p y a,send]
  have hab : H (join (join (join p y) a) b) = H (join (join p a) b) := by
    rw [join_swap p y a,join_swap (join p a) y b,extend laws send b]
  rw [ha,hab,join_swap p y b] at post
  exact transfer h post

def charge (H : Mask → M) (e : Event) : M :=
  ZeroRecovery.cond H e.symbol e.view

theorem sumCut (laws : Laws H) {a b p q : Mask} {es : List Event}
    (run : CutRun H a b p q es) (indep : Split H p a b) :
    (es.map (charge H)).sum + H p = H q := by
  induction run with
  | done p => exact zero_add _
  | @left p q y es send _ ih =>
    change ZeroRecovery.cond H y (join p b) + (es.map (charge H)).sum + H p = _
    rw [cutReceipt laws indep send,add_comm (ZeroRecovery.cond _ _ _),add_assoc]
    unfold ZeroRecovery.cond
    rw [sub_add_cancel]
    exact ih (indep.send laws send)
  | @right p q y es send _ ih =>
    change ZeroRecovery.cond H y (join p a) + (es.map (charge H)).sum + H p = _
    rw [cutReceipt laws indep.symm send,add_comm (ZeroRecovery.cond _ _ _),add_assoc]
    unfold ZeroRecovery.cond
    rw [sub_add_cancel]
    exact ih (indep.symm.send laws send).symm

theorem cutChainDirect (laws : Laws H) {a b q : Mask} {es : List Event}
    (run : CutRun H a b [] q es) (indep : Split H [] a b) :
    (es.map (charge H)).sum = H q := by
  have h := sumCut laws run indep
  rw [laws.zero,add_zero] at h
  exact h


/-! ## The two-party projection of the transcript inequality -/

private theorem earlier {p y q : Mask} (h : join q (join p y) = q) :
    join q p = q ∧ join q y = q := by
  constructor
  · calc
      join q p = join (join q (join p y)) p := congrArg (fun t => join t p) h.symm
      _ = q := by rw [join_assoc,join_swap p y p,join_self,h]
  · calc
      join q y = join (join q (join p y)) y := congrArg (fun t => join t y) h.symm
      _ = q := by rw [join_assoc,join_assoc p,join_self,h]

open ZeroTranscript in
omit [LE M] [IsLinearOrder M] [OrderedAdd M] [AddCommGroup M] in
theorem project {a b p q : Mask} {es : List Event} (run : CutRun H a b p q es) :
    Run H [] [⟨q,p⟩,⟨q,p⟩] es ∧ join q p = q := by
  induction run with
  | done p => exact ⟨Run.done _,join_self _⟩
  | @left p q y es _ _ ih =>
    obtain ⟨hp,hy⟩ := earlier ih.2
    have known : H (join (join [] q) y) = H (join [] q) := congrArg H hy
    have view : H (join (join [] (join p b)) p) = H (join [] (join p b)) := by
      rw [zero_join,join_swap,join_self]
    refine ⟨Run.more ?_ (Step.head known) (Step.tail _ (Step.head known)) view ih.1,hp⟩
    exact Nat.zero_ne_one
  | @right p q y es _ _ ih =>
    obtain ⟨hp,hy⟩ := earlier ih.2
    have known : H (join (join [] q) y) = H (join [] q) := congrArg H hy
    have view : H (join (join [] (join p a)) p) = H (join [] (join p a)) := by
      rw [zero_join,join_swap,join_self]
    refine ⟨Run.more ?_ (Step.tail _ (Step.head known)) (Step.head known) view ih.1,hp⟩
    exact fun h => Nat.zero_ne_one h.symm

/-- Each of the two observations is the full cut transcript. This
inequality does not need independence or decoding. -/
theorem cutBound (laws : Laws H) {a b q : Mask} {es : List Event}
    (run : CutRun H a b [] q es) : (es.map (charge H)).sum ≤ H q := by
  have t := ZeroTranscript.records laws (z := []) (xs := [q,q]) (es := es)
    (project run).1
  change (es.map (charge H)).sum ≤
      ZeroRecovery.cond H q [] + (ZeroRecovery.cond H q [] + 0) -
      ZeroRecovery.cond H (join q (join q [])) [] at t
  have eq : ZeroRecovery.cond H q [] = H q := by
    unfold ZeroRecovery.cond
    rw [zero_join,laws.zero]
    apply cancelR (0 : M)
    rw [sub_add_cancel,add_zero]
  rw [join_zero,join_self,eq,add_zero,add_sub_cancel] at t
  exact t

private theorem determined (laws : Laws H) {a b p q : Mask} {es : List Event}
    (run : CutRun H a b p q es) :
    H (join (join q a) b) = H (join (join p a) b) := by
  induction run with
  | done => rfl
  | @left p q y es send _ ih =>
    rw [ih,join_swap p y a,join_swap (join p a) y b,extend laws send b]
  | @right p q y es send _ ih =>
    rw [ih,join_swap (join p y) a b,join_swap p y b,
        join_swap (join p b) y a,extend laws send a,join_swap p b a]

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem inputSum {a b p q : Mask} {es : List Event}
    (run : CutRun H a b p q es) :
    (es.map (charge H)).sum +
      (ZeroRecovery.cond H p a + ZeroRecovery.cond H p b) =
      ZeroRecovery.cond H q a + ZeroRecovery.cond H q b := by
  induction run with
  | done p => exact zero_add _
  | @left p q y es send _ ih =>
    have z : ZeroRecovery.cond H y (join a p) = 0 := by
      unfold ZeroRecovery.cond
      rw [join_comm a p,send,sub_eq_add_neg,add_neg_cancel]
    rw [ZeroIO.chain,ZeroIO.chain,z,add_zero,join_comm b p] at ih
    change ZeroRecovery.cond H y (join p b) + (es.map (charge H)).sum + _ = _
    rw [add_comm (ZeroRecovery.cond H y _),add_assoc,
      add_comm (ZeroRecovery.cond H y _),add_assoc (ZeroRecovery.cond H p a)]
    exact ih
  | @right p q y es send _ ih =>
    have z : ZeroRecovery.cond H y (join b p) = 0 := by
      unfold ZeroRecovery.cond
      rw [join_comm b p,send,sub_eq_add_neg,add_neg_cancel]
    rw [ZeroIO.chain,ZeroIO.chain,z,add_zero,join_comm a p] at ih
    change ZeroRecovery.cond H y (join p a) + (es.map (charge H)).sum + _ = _
    rw [add_comm (ZeroRecovery.cond H y _),add_assoc,
      ← add_assoc (ZeroRecovery.cond H y _),add_comm (ZeroRecovery.cond H y _)]
    exact ih

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem recombine (x y a b : M) : x - a + (y - b) + (a+b) = x + y := by
  rw [add_assoc (x-a),add_comm a b,← add_assoc (y-b),sub_add_cancel,
    add_comm y a,← add_assoc,sub_add_cancel]

/-- The transcript inequality supplies the upper half of the equality.
Shannon submodularity supplies the lower half. -/
theorem cutIdentity (laws : Laws H) {a b q : Mask} {es : List Event}
    (run : CutRun H a b [] q es) (indep : Split H [] a b) :
    (es.map (charge H)).sum = H q ∧ Split H q a b := by
  have s := inputSum run
  have empty : ∀ x, ZeroRecovery.cond H [] x = 0 := by
    intro x
    unfold ZeroRecovery.cond
    rw [join_zero,sub_eq_add_neg,add_neg_cancel]
  rw [empty a,empty b,add_zero,add_zero] at s
  have hAB : H a + H b = H (join (join q a) b) := by
    unfold Split at indep
    rw [zero_join,zero_join,laws.zero,zero_add] at indep
    rw [determined laws run,zero_join]
    exact indep
  have account : (es.map (charge H)).sum + (H a + H b) =
      H (join q a) + H (join q b) := by
    rw [s]
    unfold ZeroRecovery.cond
    rw [recombine,join_comm a q,join_comm b q]
  have high := (OrderedAdd.add_le_left_iff (H a + H b)).mp (cutBound laws run)
  rw [account,hAB] at high
  have low := sub_swap (laws.diminish b q a)
  rw [add_comm (H (join (join q a) b)),add_comm (H (join q b))] at low
  have equality := le_antisymm high low
  refine ⟨cancelR (H a + H b) ?_,equality⟩
  rw [account,hAB,equality]

theorem cutChain (laws : Laws H) {a b q : Mask} {es : List Event}
    (run : CutRun H a b [] q es) (indep : Split H [] a b) :
    (es.map (charge H)).sum = H q :=
  (cutIdentity laws run indep).1

theorem cryptoFromRecords (laws : Laws H) {a b p w : Mask} {es : List Event}
    (run : CutRun H a b [] p es) (indep : Split H [] a b)
    (left : H (join (join p a) w) = H (join p a))
    (right : H (join (join p b) w) = H (join p b)) :
    H (join p w) = H p :=
  (cutIdentity laws run indep).2.common laws left right

structure Arrival where
  cut : Event
  edgePast : Mask
  view : Mask
  targets : Mask

def Seen (H : Mask → M) (a : Arrival) : Prop :=
  H (join a.view a.edgePast) = H a.view ∧
  H (join a.cut.view (join a.view a.targets)) = H a.cut.view

def arrivalInfo (H : Mask → M) (a : Arrival) :=
  ZeroRecovery.cond H a.cut.symbol a.view -
    ZeroRecovery.cond H a.cut.symbol (join a.view a.targets)

def edgeCharge (H : Mask → M) (a : Arrival) :=
  ZeroRecovery.cond H a.cut.symbol a.edgePast

private theorem firstPayment (laws : Laws H) (es : List Arrival)
    (seen : ∀ a ∈ es, Seen H a) :
    (es.map (arrivalInfo H)).sum + ((es.map Arrival.cut).map (charge H)).sum ≤
      (es.map (edgeCharge H)).sum := by
  induction es with
  | nil =>
    change (0 : M) + 0 ≤ 0
    rw [add_zero]
    exact IsPreorder.le_refl _
  | cons a es ih =>
    have tail := ih (fun b hb => seen b (List.mem_cons_of_mem a hb))
    have h₁ := observed laws (seen a List.mem_cons_self).1 a.cut.symbol
    have h₂ := observed laws (seen a List.mem_cons_self).2 a.cut.symbol
    have head : arrivalInfo H a + charge H a.cut ≤ edgeCharge H a := by
      have up := addL (arrivalInfo H a) h₂
      unfold arrivalInfo at up
      rw [sub_add_cancel] at up
      exact le_trans up h₁
    rw [List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons,shuffle]
    exact plus head tail

/-- Layer cuts from the outside towards the root. Every entry carries
its concrete two-party execution, local decodability at both shores,
and the entropy of the source messages that it separates. -/
inductive CutList (H : Mask → M) (B : Mask) (d : List (Demand M)) :
    Nat → List Mask → M → M → Prop where
  | nil : CutList H B d 0 [] 0 0
  | nextCut {k ps info cost} {a b p w : Mask} (es : List Arrival)
      (prev : CutList H B d k ps info cost)
      (run : CutRun H a b [] p (es.map Arrival.cut))
      (indep : Split H [] a b)
      (left : H (join (join p a) w) = H (join p a))
      (right : H (join (join p b) w) = H (join p b))
      (between : H (join B w) = H B)
      (mass : H w = separated d k)
      (seen : ∀ e ∈ es, Seen H e) :
      CutList H B d (k+1) (p :: ps)
        (info + (es.map (arrivalInfo H)).sum)
        (cost + (es.map (edgeCharge H)).sum)

/-- The joint cut transcript pays for every between-layer distance, in
addition to revealing the within-layer messages after B is disclosed. -/
theorem layerCharge (laws : Laws H) {B k ps info cost} {d : List (Demand M)}
    (cuts : CutList H B d k ps info cost) :
    info + crossCost d k + ZeroRecovery.cond H (union ps) B ≤ cost := by
  induction cuts with
  | nil =>
    change 0 + crossCost d 0 + (H (join B []) - H B) ≤ 0
    rw [crossZero,join_zero,sub_eq_add_neg,add_neg_cancel,add_zero,add_zero]
    exact IsPreorder.le_refl _
  | @nextCut k ps info cost a b p w es prev run indep left right between mass seen ih =>
    have pay := firstPayment laws es seen
    rw [cutChain laws run indep] at pay
    have recov := cryptoFromRecords laws run indep left right
    have c := observed laws between p
    have c' : separated d k + ZeroRecovery.cond H p B ≤ H p := by
      unfold ZeroRecovery.cond at c
      rw [join_comm w p,recov,mass] at c
      have step := (OrderedAdd.add_le_left_iff (separated d k)).mp c
      rw [sub_add_cancel,add_comm] at step
      exact step
    have inc := addL (es.map (arrivalInfo H)).sum c'
    rw [← add_assoc] at inc
    have sub : ZeroRecovery.cond H (union (p :: ps)) B ≤
        ZeroRecovery.cond H (union ps) B + ZeroRecovery.cond H p B := by
      change ZeroRecovery.cond H (join p (union ps)) B ≤ _
      rw [join_comm p,ZeroIO.chain]
      exact addL _ (laws.diminish p B (union ps))
    apply le_trans (addL _ sub)
    rw [crossStep,shuffle info _ (crossCost d k),
      shuffle (info + crossCost d k) _ (ZeroRecovery.cond H (union ps) B)]
    exact plus ih (le_trans inc pay)


/-- A cut transcript known from the layer observations and a distinguished
set of messages recoverable on both shores. -/
abbrev CutWitness (H : Mask → M) (z w : Mask) := ZeroIO.CutWitness H z w

theorem cutExact (laws : Laws H) {z w : Mask} (inst : CutWitness H z w) :
    H (join z w) = H z := by
  obtain ⟨a,b,q,es,run,indep,obs,left,right⟩ := inst
  exact composeRecovery laws obs (cryptoFromRecords laws run indep left right)

theorem directed (laws : Laws H) (links : List (Mask × Mask)) :
    (links.map fun e => H (join e.1 e.2)).sum ≤
    (links.map fun e => H e.1 + H e.2).sum := by
  induction links with
  | nil => exact IsPreorder.le_refl _
  | cons e links ih =>
    have head := sub_swap (laws.diminish e.2 [] e.1)
    rw [zero_join,zero_join,laws.zero,add_zero,add_comm] at head
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact plus head ih

/-- The joint-transcript version. The receiver-chain equation regroups
the information gains by destination. Each element of ws may use a
different cut to recover its within-layer messages. -/
theorem twoCutsJoint (laws : Laws H) {B k ps info cost} {d : List (Demand M)}
    (geom : ∀ i ∈ d, Geometry i k) (cuts : CutList H B d k ps info cost)
    (ws : List Mask) (recovery : ∀ w ∈ ws, CutWitness H (union ps) w)
    (indep : H (join B (union ws)) = H B + H (union ws))
    (mass : H (union ws) = localCost d)
    (receiverChain : info = H (union ws)) :
    distanceCost d ≤ cost := by
  have bound := layerCharge laws cuts
  have all := recoverAll laws (dom := ws) (k := union ps)
    (fun w hw => cutExact laws (recovery w hw))
  have recov := extend laws all B
  rw [join_comm (union ps) B] at recov
  have h := laws.mono (join B (union ws)) (union ps)
  rw [join_swap B (union ws) (union ps),recov,indep,add_comm] at h
  have extra : H (union ws) ≤ ZeroRecovery.cond H (union ps) B := by
    apply (OrderedAdd.add_le_left_iff (H B)).mpr
    unfold ZeroRecovery.cond
    rw [sub_add_cancel]
    exact h
  rw [receiverChain,mass] at bound
  rw [costSplit d k geom,add_comm (crossCost d k) (localCost d)]
  rw [mass] at extra
  exact le_trans (addL _ extra) bound

/-- Two disjoint cuts. The directed cost follows by subadditivity on
each edge. The geometry follows from the cut colors and realizing
walks via geometryOfCuts. -/
theorem twoCuts (laws : Laws H) {B k ps info cost} {d : List (Demand M)}
    (geom : ∀ i ∈ d, Geometry i k) (cuts : CutList H B d k ps info cost)
    (ws : List Mask) (recovery : ∀ w ∈ ws, CutWitness H (union ps) w)
    (indep : H (join B (union ws)) = H B + H (union ws))
    (mass : H (union ws) = localCost d)
    (receiverChain : info = H (union ws))
    (links : List (Mask × Mask))
    (edgeChain : cost = (links.map fun e => H (join e.1 e.2)).sum) :
    distanceCost d ≤ (links.map fun e => H e.1 + H e.2).sum := by
  apply le_trans _ (directed laws links)
  rw [← edgeChain]
  exact twoCutsJoint laws geom cuts ws recovery indep mass receiverChain

#print axioms bipartite
#print axioms geometryOfCuts
#print axioms rootParity
#print axioms tickCount
#print axioms layerDistance
#print axioms crossStep
#print axioms costSplit
#print axioms cutReceipt
#print axioms project
#print axioms cutBound
#print axioms inputSum
#print axioms cutIdentity
#print axioms cryptoFromRecords
#print axioms cutChain
#print axioms layerCharge
#print axioms directed
#print axioms twoCutsJoint
#print axioms twoCuts

end NCC41.ZeroLayers
