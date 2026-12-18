import Foundations.Transcript

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-!
# Input-output and informational dominance by chronological replay

Masks, entropy laws and cut executions come from ZeroRecovery. After
restricting the schedule to the chosen nodes, the state at each node is
its private input together with every symbol it has seen. Updating the
joint state on an internal or outgoing send incurs no entropy charge.
On arrival the increase is at most the receiver's incremental entropy.
-/

namespace NCC41.ZeroIO
open Lean.Grind Std
open AddCommMonoid AddCommGroup
open NCC41.ZeroRecovery

variable {M : Type} [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M]
  {H : Mask → M}

def charge (H : Mask → M) (z : Mask) (e : Event) : M :=
  ZeroRecovery.cond H e.symbol (join z e.view)

def see (xs : List Mask) (i : Nat) (y : Mask) :=
  xs.modify i (fun a => join a y)

def record (xs : List Mask) (e : Event) :=
  see (see xs e.sender e.symbol) e.receiver e.symbol

/-- The three cases correspond to an internal transmission, an incoming
transmission and an outgoing transmission. Events wholly outside the
group play no role. The two sublists contain internal events and arrivals. -/
inductive LocalRun (H : Mask → M) :
    List Mask → List Event → List Event → List Mask → Prop where
  | done (xs : List Mask) : LocalRun H xs [] [] xs
  | inside {xs ys : List Mask} {es bs : List Event} {e : Event} {a : Mask}
      (ne : e.sender ≠ e.receiver)
      (hs : xs[e.sender]? = some a) (hr : xs[e.receiver]? = some e.view)
      (send : H (join a e.symbol) = H a)
      (tail : LocalRun H (record xs e) es bs ys) : LocalRun H xs (e :: es) bs ys
  | enter {xs ys : List Mask} {es bs : List Event} {e : Event}
      (hr : xs[e.receiver]? = some e.view)
      (tail : LocalRun H (see xs e.receiver e.symbol) es bs ys) :
      LocalRun H xs es (e :: bs) ys
  | leave {xs ys : List Mask} {es bs : List Event} {e : Event} {a : Mask}
      (hs : xs[e.sender]? = some a) (send : H (join a e.symbol) = H a)
      (tail : LocalRun H (see xs e.sender e.symbol) es bs ys) :
      LocalRun H xs es bs ys

private theorem unchanged {xs : List Mask} {i j : Nat} (ne : i ≠ j) (y : Mask) :
    (see xs i y)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (ne rfl)
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih (fun h => ne (congrArg Nat.succ h))

private theorem covered {xs : List Mask} {i : Nat} {r : Mask}
    (hr : xs[i]? = some r) : join (union xs) r = union xs := by
  induction xs generalizing i with
  | nil =>
    rw [List.getElem?_nil] at hr
    cases hr
  | cons a xs ih =>
    cases i with
    | zero =>
      change some a = some r at hr
      cases hr
      change join (join r (union xs)) r = _
      rw [join_swap, join_self]
      rfl
    | succ i =>
      change join (join a (union xs)) r = _
      rw [join_assoc,ih (i := i) hr]
      rfl

private theorem update {xs : List Mask} {i : Nat} {r : Mask} (hr : xs[i]? = some r)
    (y : Mask) : union (see xs i y) = join (union xs) y := by
  induction xs generalizing i with
  | nil =>
    rw [List.getElem?_nil] at hr
    cases hr
  | cons a xs ih =>
    cases i with
    | zero => exact join_swap a y (union xs)
    | succ i =>
      change join a (union (see xs i y)) = join (join a (union xs)) y
      rw [ih (i := i) hr,join_assoc]

private theorem recordUnion {xs : List Mask} {e : Event} {a : Mask}
    (ne : e.sender ≠ e.receiver)
    (hs : xs[e.sender]? = some a) (hr : xs[e.receiver]? = some e.view) :
    union (record xs e) = join (union xs) e.symbol := by
  have hr' : (see xs e.sender e.symbol)[e.receiver]? = some e.view :=
    (unchanged ne _).trans hr
  unfold record
  rw [update hr', update hs, join_assoc, join_self]

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem chain (H : Mask → M) (x y z : Mask) :
    ZeroRecovery.cond H (join x y) z =
      ZeroRecovery.cond H x z + ZeroRecovery.cond H y (join z x) := by
  unfold ZeroRecovery.cond
  rw [← join_assoc, add_comm, sub_eq_add_neg (H (join z x)) (H z),
      ← add_assoc, sub_add_cancel, sub_eq_add_neg]

theorem subadd (laws : Laws H) (xs : List Mask) (z : Mask) :
    ZeroRecovery.cond H (union xs) z ≤
      (xs.map (fun x => ZeroRecovery.cond H x z)).sum := by
  induction xs with
  | nil =>
    change H (join z []) - H z ≤ 0
    rw [join_zero,sub_eq_add_neg,add_neg_cancel]
    exact IsPreorder.le_refl _
  | cons x xs ih =>
    change ZeroRecovery.cond H (join x (union xs)) z ≤
      ZeroRecovery.cond H x z + (xs.map (fun y => ZeroRecovery.cond H y z)).sum
    rw [chain]
    exact addL _ (le_trans (laws.diminish (union xs) z x) ih)

private theorem sendFree (laws : Laws H) {xs : List Mask} {i : Nat} {a y : Mask}
    (hs : xs[i]? = some a) (send : H (join a y) = H a) (z : Mask) :
    ZeroRecovery.cond H (join (union xs) y) z = ZeroRecovery.cond H (union xs) z := by
  have det := composeRecovery laws (congrArg H (covered hs)) send
  unfold ZeroRecovery.cond
  rw [← join_assoc, join_comm z (union xs), extend laws det z]

private theorem receive (laws : Laws H) {xs : List Mask} {e : Event}
    (hr : xs[e.receiver]? = some e.view) (z : Mask) :
    ZeroRecovery.cond H (join (union xs) e.symbol) z ≤
    ZeroRecovery.cond H (union xs) z + charge H z e := by
  have h := laws.diminish e.symbol (join z e.view) (union xs)
  rw [join_swap, join_assoc, covered hr] at h
  rw [chain]
  exact addL _ h

/-- Any initial correlations within the group can be retained. -/
theorem jointCost (laws : Laws H) {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) (z : Mask) :
    ZeroRecovery.cond H (union ys) z ≤
      ZeroRecovery.cond H (union xs) z + (bs.map (charge H z)).sum := by
  induction run with
  | done xs =>
    rw [List.map_nil,List.sum_nil,add_zero]
    exact IsPreorder.le_refl _
  | @inside xs ys es bs e a ne hs hr send _ ih =>
    rw [recordUnion ne hs hr,sendFree laws hs send z] at ih
    exact ih
  | @enter xs ys es bs e hr _ ih =>
    rw [update hr] at ih
    have h := (OrderedAdd.add_le_left_iff (bs.map (charge H z)).sum).mp (receive laws hr z)
    rw [add_assoc] at h
    exact le_trans ih h
  | @leave xs ys es bs e a hs send _ ih =>
    rw [update hs,sendFree laws hs send z] at ih
    exact ih

/-- Corollary (input-output), for arbitrary common conditioning. -/
theorem inputOutputDirect (laws : Laws H) {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) (z : Mask) :
    ZeroRecovery.cond H (union ys) z ≤
      (xs.map (fun x => ZeroRecovery.cond H x z)).sum + (bs.map (charge H z)).sum :=
  le_trans (jointCost laws run z)
    ((OrderedAdd.add_le_left_iff _).mp (subadd laws xs z))


/-! ## Second derivation, through the full transcript inequality -/

open ZeroTranscript

private def Later (xs ys : List Mask) : Prop :=
  ∀ (i : Nat) (a : Mask), xs[i]? = some a → ∃ x, ys[i]? = some x ∧ join x a = x

private theorem changed {xs : List Mask} {i : Nat} {a : Mask}
    (h : xs[i]? = some a) (y : Mask) : (see xs i y)[i]? = some (join a y) := by
  induction xs generalizing i with
  | nil =>
    rw [List.getElem?_nil] at h
    cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      change some x = some a at h
      cases h
      rfl
    | succ i => exact ih (i := i) h

private theorem before {xs ys : List Mask} {i : Nat} {y : Mask}
    (h : Later (see xs i y) ys) : Later xs ys := by
  intro j a hr
  cases Nat.decEq i j with
  | isTrue eq =>
    cases eq
    obtain ⟨x,hx,e⟩ := h _ _ (changed hr y)
    refine ⟨x,hx,?_⟩
    calc
      join x a = join (join x (join a y)) a := congrArg (fun b => join b a) e.symm
      _ = x := by rw [join_assoc,join_swap a y a,join_self,e]
  | isFalse ne => exact h _ _ ((unchanged ne _).trans hr)

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem later {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) : Later xs ys := by
  induction run with
  | done => exact fun _ a hr => ⟨a,hr,join_self a⟩
  | inside _ _ _ _ _ ih => exact before (before ih)
  | enter _ _ ih => exact before ih
  | leave _ _ _ ih => exact before ih

private def Past (xs : List Mask) (ts : List Tape) (ys : List Mask) : Prop :=
  ∀ (i : Nat) (a : Mask), xs[i]? = some a →
    ∃ r x, ts[i]? = some ⟨x,r⟩ ∧ ys[i]? = some x ∧ join a r = a

private theorem initAt {ys : List Mask} {i : Nat} {x : Mask} (h : ys[i]? = some x) :
    (initial ys)[i]? = some ⟨x,[]⟩ := by
  induction ys generalizing i with
  | nil =>
    rw [List.getElem?_nil] at h
    cases h
  | cons y ys ih =>
    cases i with
    | zero =>
      change some y = some x at h
      cases h
      rfl
    | succ i => exact ih (i := i) h

private def push (ts : List Tape) (i : Nat) (y : Mask) :=
  ts.modify i (fun a => ⟨a.observation,join a.past y⟩)

private theorem pushAt {ts : List Tape} {i : Nat} {x r : Mask}
    (h : ts[i]? = some ⟨x,r⟩) (y : Mask) :
    (push ts i y)[i]? = some ⟨x,join r y⟩ := by
  induction ts generalizing i with
  | nil =>
    rw [List.getElem?_nil] at h
    cases h
  | cons a ts ih =>
    cases i with
    | zero =>
      change some a = some _ at h
      cases h
      rfl
    | succ i => exact ih (i := i) h

private theorem pushOther {ts : List Tape} {i j : Nat} (ne : i ≠ j) (y : Mask) :
    (push ts i y)[j]? = ts[j]? := by
  induction ts generalizing i j with
  | nil => cases i <;> rfl
  | cons a ts ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (ne rfl)
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih (fun h => ne (congrArg Nat.succ h))

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem recordStep {ts : List Tape} {i : Nat} {x r z y : Mask}
    (h : ts[i]? = some ⟨x,r⟩)
    (visible : H (join (join z x) y) = H (join z x)) :
    Step H z y i ts r (push ts i y) := by
  induction ts generalizing i with
  | nil =>
    rw [List.getElem?_nil] at h
    cases h
  | cons a ts ih =>
    cases i with
    | zero =>
      change some a = some _ at h
      cases h
      exact Step.head visible
    | succ i => exact Step.tail a (ih (i := i) h)

private theorem pastMore {xs ys : List Mask} {ts : List Tape} {i : Nat} {a : Mask}
    (h : Past xs ts ys) (hi : xs[i]? = some a) (y : Mask) :
    Past (see xs i y) ts ys ∧ Past (see xs i y) (push ts i y) ys := by
  have aux : ∀ (j : Nat) (b : Mask), (see xs i y)[j]? = some b →
      (∃ r x, ts[j]? = some ⟨x,r⟩ ∧ ys[j]? = some x ∧ join b r = b) ∧
      (∃ r x, (push ts i y)[j]? = some ⟨x,r⟩ ∧ ys[j]? = some x ∧ join b r = b) := by
    intro j b hb
    cases Nat.decEq i j with
    | isTrue eq =>
      cases eq
      have bEq := Option.some.inj ((changed hi y).symm.trans hb)
      cases bEq
      obtain ⟨r,x,ht,hx,hr⟩ := h _ _ hi
      have eqr : join (join a y) r = join a y := by rw [join_swap,hr]
      exact ⟨⟨r,x,ht,hx,eqr⟩,⟨join r y,x,pushAt ht y,hx,
        by rw [← join_assoc,eqr,join_assoc,join_self]⟩⟩
    | isFalse ne =>
      obtain ⟨r,x,ht,hx,hr⟩ := h _ _ ((unchanged ne _).symm.trans hb)
      exact ⟨⟨r,x,ht,hx,hr⟩,⟨r,x,(pushOther ne _).trans ht,hx,hr⟩⟩
  exact ⟨fun j b hb => (aux j b hb).1,fun j b hb => (aux j b hb).2⟩

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem takeStep {xs ys : List Mask} {ts : List Tape} {i : Nat} {a y : Mask}
    (past : Past xs ts ys) (hi : xs[i]? = some a)
    (future : Later (see xs i y) ys) (H : Mask → M) (z : Mask) :
    ∃ r, Step H z y i ts r (push ts i y) ∧ join a r = a := by
  obtain ⟨r,x,ht,hx,hr⟩ := past _ _ hi
  obtain ⟨w,hw,hy⟩ := future _ _ (changed hi y)
  have wx := Option.some.inj (hw.symm.trans hx)
  cases wx
  have known : join x y = x :=
    calc
      join x y = join (join x (join a y)) y := congrArg (fun b => join b y) hy.symm
      _ = x := by rw [join_assoc, join_assoc a, join_self, hy]
  exact ⟨r,recordStep ht (by rw [join_assoc,known]),hr⟩

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem retained {xs ys : List Mask} {es bs : List Event} {ts : List Tape}
    (run : LocalRun H xs es bs ys) (past : Past xs ts ys) (z : Mask) :
    Run H z ts es := by
  induction run generalizing ts with
  | done => exact Run.done _
  | @inside xs ys es bs e a ne hs hr send tail ih =>
    have hr' : (see xs e.sender e.symbol)[e.receiver]? = some e.view :=
      (unchanged ne _).trans hr
    have next := (pastMore past hs e.symbol).2
    have future := later tail
    obtain ⟨a',sender,_⟩ := takeStep past hs
      (before (i := e.receiver) (y := e.symbol) future) H z
    obtain ⟨b',receiver,hb⟩ := takeStep next hr' future H z
    exact Run.more ne sender receiver (by rw [join_assoc,hb])
      (ih (pastMore next hr' e.symbol).2)
  | @enter xs ys es bs e hr _ ih => exact ih (pastMore past hr e.symbol).1
  | @leave xs ys es bs e a hs _ _ ih => exact ih (pastMore past hs e.symbol).1

omit [AddCommGroup M] [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem localValid {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) (z : Mask) :
    Valid H z ys es := by
  have init : Past xs (initial ys) ys := by
    intro i a ha
    obtain ⟨x,hx,_⟩ := later run i a ha
    exact ⟨[],x,initAt hx,hx,join_zero a⟩
  exact retained run init z

def amount (H : Mask → M) (z : Mask) (xs : List Mask) :=
  (xs.map (fun x => ZeroRecovery.cond H x z)).sum

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
theorem sumSeen {xs : List Mask} {i : Nat} {a : Mask}
    (hi : xs[i]? = some a) (H : Mask → M) (z y : Mask) :
    amount H z (see xs i y) =
    amount H z xs + ZeroRecovery.cond H y (join z a) := by
  induction xs generalizing i with
  | nil =>
    rw [List.getElem?_nil] at hi
    cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      change some x = some a at hi
      cases hi
      change ZeroRecovery.cond H (join a y) z + amount H z xs =
        ZeroRecovery.cond H a z + amount H z xs + ZeroRecovery.cond H y (join z a)
      rw [chain,add_assoc,add_assoc,add_comm (ZeroRecovery.cond H y (join z a))]
    | succ i =>
      change ZeroRecovery.cond H x z + amount H z (see xs i y) =
        ZeroRecovery.cond H x z + amount H z xs + ZeroRecovery.cond H y (join z a)
      rw [ih (i := i) hi, add_assoc]

private theorem zeroSend (laws : Laws H) {a y : Mask} (send : H (join a y) = H a)
    (z : Mask) : ZeroRecovery.cond H y (join z a) = 0 := by
  unfold ZeroRecovery.cond
  rw [join_comm z a,extend laws send z,sub_eq_add_neg,add_neg_cancel]

theorem localChain (laws : Laws H) {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) (z : Mask) :
    amount H z ys = amount H z xs + (bs.map (charge H z)).sum +
      (es.map (charge H z)).sum := by
  induction run with
  | done xs => rw [List.map_nil,List.sum_nil,add_zero,add_zero]
  | @inside xs ys es bs e a ne hs hr send _ ih =>
    have hr' : (see xs e.sender e.symbol)[e.receiver]? = some e.view :=
      (unchanged ne _).trans hr
    rw [ih,record,sumSeen hr',sumSeen hs,zeroSend laws send z,add_zero,
      List.map_cons,List.sum_cons]
    change amount H z xs + charge H z e + (bs.map (charge H z)).sum +
      (es.map (charge H z)).sum = _
    rw [add_assoc (amount H z xs) (charge H z e),
      add_comm (charge H z e) (bs.map (charge H z)).sum,
      ← add_assoc (amount H z xs),add_assoc (amount H z xs + (bs.map (charge H z)).sum)]
  | @enter xs ys es bs e hr _ ih =>
    rw [ih,sumSeen hr,List.map_cons,List.sum_cons,add_assoc (amount H z xs)]
    rfl
  | @leave xs ys es bs e a hs send _ ih =>
    rw [ih,sumSeen hs,zeroSend laws send z,add_zero]

/-- Corollary (input-output) obtained from the transcript inequality.
The internal charges cancel against their occurrences in localChain. -/
theorem inputOutput (laws : Laws H) {xs ys : List Mask} {es bs : List Event}
    (run : LocalRun H xs es bs ys) (z : Mask) :
    ZeroRecovery.cond H (union ys) z ≤
      (xs.map (fun x => ZeroRecovery.cond H x z)).sum + (bs.map (charge H z)).sum := by
  have h := records laws (localValid run z)
  change (es.map (charge H z)).sum ≤ amount H z ys - ZeroRecovery.cond H (union ys) z at h
  have u := (OrderedAdd.add_le_left_iff (ZeroRecovery.cond H (union ys) z)).mp h
  rw [sub_add_cancel,localChain laws run z,add_comm (es.map (charge H z)).sum] at u
  exact (OrderedAdd.add_le_left_iff _).mpr u


/-- Replay data for the first recovery operation. The output mask can
include all internal and outgoing symbols and every demand decoded in
the group. Sources and incoming symbols are functions of z. -/
def ReplayWitness (H : Mask → M) (z w : Mask) : Prop :=
  ∃ xs ys es bs, LocalRun H xs es bs ys ∧
    (∀ x ∈ xs, H (join z x) = H z) ∧
    (∀ e ∈ bs, H (join z e.symbol) = H z) ∧
    H (join (union ys) w) = H (union ys)

omit [LE M] [IsLinearOrder M] [OrderedAdd M] in
private theorem zeroTerms {α : Type} {l : List α} {f : α → M}
    (hf : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,hf a List.mem_cons_self,
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),add_zero]

/-- Equation (inputexact), derived using the version of inputOutput
that actually selects all internal transmissions. -/
theorem inputExact (laws : Laws H) {z w : Mask} (inst : ReplayWitness H z w) :
    H (join z w) = H z := by
  obtain ⟨xs,ys,es,bs,run,sources,incoming,decode⟩ := inst
  have hs : (xs.map (fun x => ZeroRecovery.cond H x z)).sum = 0 := by
    apply zeroTerms
    intro x hx
    change H (join z x) - H z = 0
    rw [sources x hx,sub_eq_add_neg,add_neg_cancel]
  have hb : (bs.map (charge H z)).sum = 0 := by
    apply zeroTerms
    intro e he
    change H (join (join z e.view) e.symbol) - H (join z e.view) = 0
    rw [extend laws (incoming e he) e.view,sub_eq_add_neg,add_neg_cancel]
  have h := inputOutput laws run z
  rw [hs,hb,add_zero] at h
  have hi := (OrderedAdd.add_le_left_iff (H z)).mp h
  unfold ZeroRecovery.cond at hi
  rw [sub_add_cancel,zero_add] at hi
  exact composeRecovery laws (le_antisymm hi (laws.mono _ _)) decode

/-- Cut data for the second recovery operation. The entire cut
transcript must be recoverable from the current observation. -/
def CutWitness (H : Mask → M) (z w : Mask) : Prop :=
  ∃ a b q es, CutRun H a b [] q es ∧ Split H [] a b ∧
    H (join z q) = H z ∧
    H (join (join q a) w) = H (join q a) ∧ H (join (join q b) w) = H (join q b)

theorem cutExact (laws : Laws H) {z w : Mask} (inst : CutWitness H z w) :
    H (join z w) = H z := by
  obtain ⟨a,b,q,es,run,indep,obs,left,right⟩ := inst
  exact composeRecovery laws obs (crypto laws run indep left right)

inductive Derived (H : Mask → M) (k : Mask) : Mask → Prop where
  | initial : Derived H k k
  | replay {z w : Mask} (prev : Derived H k z) (op : ReplayWitness H z w) :
      Derived H k (join z w)
  | cut {z w : Mask} (prev : Derived H k z) (op : CutWitness H z w) :
      Derived H k (join z w)

theorem recoveryJoint (laws : Laws H) {k d : Mask} (h : Derived H k d) (y : Mask) :
    H (join d y) = H (join k y) := by
  induction h with
  | initial => rfl
  | @replay z w _ op ih =>
    rw [join_swap z w y,extend laws (inputExact laws op) y,ih]
  | @cut z w _ op ih =>
    rw [join_swap z w y,extend laws (cutExact laws op) y,ih]

/-- Informational dominance for every finite execution of O1 and O2.
Identifying their maximal closure with semantic dominance uses Yin et al.
The separate semantic statement is in ZeroRecovery.semanticDominance. -/
theorem dominance (laws : Laws H) {k dom : Mask} (yin : Derived H k dom) :
    ZeroRecovery.cond H dom k = 0 ∧ H dom = H k := by
  have hd := recoveryJoint laws yin dom
  rw [join_self] at hd
  have he := recoveryJoint laws yin []
  rw [join_zero,join_zero] at he
  refine ⟨?_,he⟩
  unfold ZeroRecovery.cond
  rw [← hd,he,sub_eq_add_neg,add_neg_cancel]

#print axioms LocalRun
#print axioms jointCost
#print axioms inputOutputDirect
#print axioms localValid
#print axioms localChain
#print axioms inputOutput
#print axioms inputExact
#print axioms cutExact
#print axioms recoveryJoint
#print axioms dominance

end NCC41.ZeroIO
