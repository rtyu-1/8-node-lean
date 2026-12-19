import K33e.Protocol.Interface

/-!
# From a causal communication schedule to the finite information inequality

A label identifies an input coordinate or a transmitted symbol. Each vertex
retains its own inputs and received symbols. Determinism is expressed by zero
conditional entropy given the sender's *current* local view. The receiving
vertex is the only one whose view is updated.

We account for the joint entropy of the views outside a region, less the
entropy of their original inputs, with previously disclosed inputs adjoined
to both tuples. This form lets the two chains of increments telescope without
assuming a potential identity or any entropy bound on a complete transcript.
-/

namespace K33e.Protocol

open Lean.Grind

abbrev Views (V A : Type) := V → A → Prop

structure Send (V A R : Type) where
  sender : V
  receiver : V
  label : A
  cost : R

variable {V A R : Type}

def blank (A : Type) : A → Prop := fun _ => False

def join (P Q : A → Prop) : A → Prop := fun a => P a ∨ Q a

def start (raw : A → Prop) (src : A → V) : Views V A :=
  fun z a => raw a ∧ src a = z

def receive (W : Views V A) (e : Send V A R) : Views V A :=
  fun z a => W z a ∨ (z = e.receiver ∧ a = e.label)

def finish (W : Views V A) : List (Send V A R) → Views V A
  | [] => W
  | e :: es => finish (receive W e) es

def outside (W : Views V A) (C : Region V) : A → Prop :=
  fun a => ∃ z, ¬ C z ∧ W z a

variable {raw : A → Prop} {src dst : A → V} {W : Views V A} {e : Send V A R}

theorem outside_local (W : Views V A) (z : V) : outside W (except z) = W z := by
  funext a
  apply propext
  simp [outside, except]

theorem outside_start (raw : A → Prop) (src : A → V) (C : Region V) :
    outside (start raw src) C = fun a => raw a ∧ ¬ C (src a) := by
  funext a
  apply propext
  constructor
  · rintro ⟨z, hz, ha, rfl⟩
    exact ⟨ha, hz⟩
  · exact fun h => ⟨src a, h.2, h.1, rfl⟩

theorem outside_receive (W : Views V A) (e : Send V A R) {C : Region V}
    (hv : ¬ C e.receiver) :
    outside (receive W e) C = insert e.label (outside W C) := by
  funext a
  apply propext
  constructor
  · rintro ⟨z, hz, hz' | ⟨_, ha⟩⟩
    · exact .inr ⟨z, hz, hz'⟩
    · exact .inl ha
  · rintro (ha | ⟨z, hz, hz'⟩)
    · exact ⟨e.receiver, hv, .inr ⟨rfl, ha⟩⟩
    · exact ⟨z, hz, .inl hz'⟩

theorem outside_unchanged (W : Views V A) (e : Send V A R) {C : Region V}
    (hv : C e.receiver) : outside (receive W e) C = outside W C := by
  funext a
  apply propext
  constructor
  · rintro ⟨z, hz, hz' | ⟨rfl, _⟩⟩
    · exact ⟨z, hz, hz'⟩
    · exact False.elim (hz hv)
  · rintro ⟨z, hz, hz'⟩
    exact ⟨z, hz, .inl hz'⟩

variable [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {H : (A → Prop) → R} {edge : V → V → Prop}
  {d : V → V → R} {potential : State V R → R}

def Independent (H : (A → Prop) → R) (raw : A → Prop) : Prop :=
  ∀ x, raw x → inc H x (fun a => raw a ∧ a ≠ x) = inc H x (blank A)

structure Legal (H : (A → Prop) → R) (edge : V → V → Prop)
    (W : Views V A) (e : Send V A R) : Prop where
  physical : edge e.sender e.receiver
  causal : inc H e.label (W e.sender) = 0
  alphabet : inc H e.label (blank A) ≤ e.cost

def Causal (H : (A → Prop) → R) (edge : V → V → Prop)
    (W : Views V A) : List (Send V A R) → Prop
  | [] => True
  | e :: es => Legal H edge W e ∧ Causal H edge (receive W e) es

structure Invariant (H : (A → Prop) → R) (raw : A → Prop)
    (src : A → V) (W : Views V A) : Prop where
  retained : ∀ z a, start raw src z a → W z a
  determined : H (outside W (blank V)) = H raw

def state (H : (A → Prop) → R) (raw : A → Prop) (src : A → V)
    (W : Views V A) (P : A → Prop) : State V R :=
  fun C => H (join P (outside W C)) - H (join P (outside (start raw src) C))

def info (H : (A → Prop) → R) (x : A) (P U : A → Prop) : R :=
  inc H x P - inc H x (join P U)

def charge (d : V → V → R) (e : Send V A R) : R :=
  d e.sender e.receiver * e.cost

def demand (H : (A → Prop) → R) (src dst : A → V)
    (W : Views V A) (d : V → V → R) (x : A) : R :=
  d (src x) (dst x) * info H x (blank A) (W (dst x))

omit [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem invariant_start (H : (A → Prop) → R) (raw : A → Prop) (src : A → V) :
    Invariant H raw src (start raw src) := by
  refine ⟨fun _ _ h => h, ?_⟩
  rw [outside_start]
  simp [blank]

theorem Shannon.inc_nonneg (h : Shannon H) (x : A) (S : A → Prop) :
    0 ≤ inc H x S := by
  have := h.mono S (insert x S) (fun _ ha => .inr ha)
  unfold inc
  grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Shannon.inc_le (h : Shannon H) (x : A) (S : A → Prop) :
    inc H x S ≤ inc H x (blank A) :=
  h.dimin x _ _ (fun _ ha => False.elim ha)

theorem Legal.determined (h : Shannon H) (l : Legal H edge W e)
    {C : Region V} (hu : ¬ C e.sender) : inc H e.label (outside W C) = 0 := by
  have hi := h.dimin e.label (W e.sender) (outside W C)
    (fun _ ha => ⟨e.sender, hu, ha⟩)
  have lo := h.inc_nonneg e.label (outside W C)
  rw [l.causal] at hi
  grind

theorem Invariant.step (inv : Invariant H raw src W) (h : Shannon H)
    (l : Legal H edge W e) : Invariant H raw src (receive W e) := by
  refine ⟨fun z a ha => .inl (inv.retained z a ha), ?_⟩
  have hv : ¬ blank V e.receiver := id
  have hu : ¬ blank V e.sender := id
  rw [outside_receive W e hv, ← inv.determined]
  have he := l.determined h hu
  unfold inc at he
  grind

theorem Invariant.finish (inv : Invariant H raw src W) (h : Shannon H)
    {es : List (Send V A R)} (run : Causal H edge W es) :
    Invariant H raw src (Protocol.finish W es) := by
  induction es generalizing W with
  | nil => exact inv
  | cons e es ih =>
    exact ih (inv.step h run.1) run.2

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem state_start (H : (A → Prop) → R) (raw : A → Prop) (src : A → V)
    (P : A → Prop) : state H raw src (start raw src) P = fun _ => 0 := by
  funext C
  unfold state
  grind

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem state_end (h : Shannon H) (inv : Invariant H raw src W) :
    state H raw src W raw = fun _ => 0 := by
  funext C
  have lo := h.mono raw (join raw (outside W C)) (fun _ ha => .inl ha)
  have hi := h.mono (join raw (outside W C)) (outside W (blank V)) (by
    rintro a (ha | ⟨z, _, hz⟩)
    · exact ⟨src a, id, inv.retained _ _ ⟨ha, rfl⟩⟩
    · exact ⟨z, id, hz⟩)
  rw [inv.determined] at hi
  have eq : join raw (outside (start raw src) C) = raw := by
    rw [outside_start]
    funext a
    apply propext
    grind [join]
  unfold state
  rw [eq]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem state_blank (H : (A → Prop) → R) (raw : A → Prop) (src : A → V)
    (W : Views V A) (C : Region V) :
    state H raw src W (blank A) C =
      H (outside W C) - H (outside (start raw src) C) := by
  have he (S : A → Prop) : join (blank A) S = S := by
    funext a
    simp [join, blank]
  simp only [state, he]

/-- The conditional increment is charged only when a symbol travels from
inside to outside. In particular, a symbol already computable by the
outside views contributes exactly zero. -/
theorem transmit (h : Shannon H) (l : Legal H edge W e)
    (raw : A → Prop) (src : A → V) (C : Region V) :
    state H raw src (receive W e) (blank A) C - state H raw src W (blank A) C =
      bit R (C e.sender) * bit R (¬ C e.receiver) * inc H e.label (outside W C) := by
  rw [state_blank, state_blank]
  by_cases hv : C e.receiver
  · rw [outside_unchanged W e hv]
    simp only [bit, if_neg (show ¬ ¬ C e.receiver from fun hn => hn hv)]
    grind
  rw [outside_receive W e hv]
  by_cases hu : C e.sender
  · simp only [bit, if_pos hu, if_pos hv, inc]
    grind
  · have he := l.determined h hu
    unfold inc at he
    simp only [bit, if_neg hu]
    grind

theorem transmit_local (h : Shannon H) (l : Legal H edge W e)
    (raw : A → Prop) (src : A → V) (z : V) :
    state H raw src (receive W e) (blank A) (except z) -
      state H raw src W (blank A) (except z) =
      bit R (z ≠ e.sender) * bit R (z = e.receiver) * inc H e.label (W e.receiver) := by
  rw [transmit h l, outside_local]
  have hu : except z e.sender = (z ≠ e.sender) := propext ne_comm
  have hv : (¬ except z e.receiver) = (z = e.receiver) := by
    apply propext
    simp [except, eq_comm]
  rw [hu, hv]
  by_cases hz : z = e.receiver
  · rw [hz]
  · simp only [bit, if_neg hz]
    grind

/-! ## Revealing the inputs in a fixed order -/

variable {P U : A → Prop} {x : A}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inc_of_mem (H : (A → Prop) → R) (hu : U x) : inc H x U = 0 := by
  have eq : insert x U = U := by
    funext a
    apply propext
    exact ⟨fun h => h.elim (fun ha => ha.symm ▸ hu) id, Or.inr⟩
  rw [inc, eq]
  grind

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Independent.fresh (ind : Independent H raw) (h : Shannon H)
    (hx : raw x) (hp : ∀ a, P a → raw a) (new : ¬ P x) :
    inc H x P = inc H x (blank A) := by
  have hi := h.inc_le x P
  have lo := h.dimin x P (fun a => raw a ∧ a ≠ x)
    (fun a ha => ⟨hp a ha, fun e => new (e ▸ ha)⟩)
  rw [ind x hx] at lo
  grind

theorem Shannon.info_nonneg (h : Shannon H) (x : A) (P U : A → Prop) :
    0 ≤ info H x P U := by
  have := h.dimin x P (join P U) (fun _ ha => .inl ha)
  unfold info
  grind

theorem Shannon.info_mono (h : Shannon H) (x : A) (P U T : A → Prop)
    (sub : ∀ a, U a → T a) : info H x P U ≤ info H x P T := by
  have := h.dimin x (join P U) (join P T)
    (fun a ha => ha.imp id (sub a))
  unfold info
  grind

theorem Independent.info_le (ind : Independent H raw) (h : Shannon H)
    (hx : raw x) (hp : ∀ a, P a → raw a) (new : ¬ P x) (U : A → Prop) :
    info H x (blank A) U ≤ info H x P U := by
  have := h.dimin x (join (blank A) U) (join P U)
    (fun _ ha => ha.imp False.elim id)
  unfold info
  rw [ind.fresh h hx hp new]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Chain rule in difference form. -/
theorem disclose_delta (H : (A → Prop) → R) (raw : A → Prop) (src : A → V)
    (W : Views V A) (P : A → Prop) (x : A) (C : Region V) :
    state H raw src W P C - state H raw src W (insert x P) C =
      inc H x (join P (outside (start raw src) C)) - inc H x (join P (outside W C)) := by
  have eq (U : A → Prop) : join (insert x P) U = insert x (join P U) := by
    funext a
    exact propext or_assoc
  unfold state inc
  rw [eq, eq]
  grind

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Outside a region containing the source the original inputs are
independent of the new disclosure. Otherwise the outside already knows it. -/
theorem disclose (h : Shannon H) (ind : Independent H raw) (inv : Invariant H raw src W)
    (hx : raw x) (hp : ∀ a, P a → raw a) (new : ¬ P x) (C : Region V) :
    state H raw src W P C - state H raw src W (insert x P) C =
      bit R (C (src x)) * info H x P (outside W C) := by
  rw [disclose_delta, outside_start]
  by_cases hs : C (src x)
  · have sub : ∀ a, join P (fun a => raw a ∧ ¬ C (src a)) a → raw a :=
      fun a ha => ha.elim (hp a) And.left
    have nh : ¬ join P (fun a => raw a ∧ ¬ C (src a)) x :=
      fun ha => ha.elim new (fun hw => hw.2 hs)
    simp only [bit, if_pos hs, info, ind.fresh h hx sub nh, ind.fresh h hx hp new]
    grind
  · have old : join P (fun a => raw a ∧ ¬ C (src a)) x := .inr ⟨hx, hs⟩
    have now : join P (outside W C) x := .inr ⟨src x, hs, inv.retained _ _ ⟨hx, rfl⟩⟩
    rw [inc_of_mem H old, inc_of_mem H now]
    simp only [bit, if_neg hs]
    grind

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem disclose_local (h : Shannon H) (ind : Independent H raw) (inv : Invariant H raw src W)
    (hx : raw x) (hp : ∀ a, P a → raw a) (new : ¬ P x) (z : V) :
    state H raw src W P (except z) - state H raw src W (insert x P) (except z) =
      bit R (z ≠ src x) * info H x P (W z) := by
  rw [disclose h ind inv hx hp new, outside_local,
    show except z (src x) = (z ≠ src x) from propext ne_comm]

theorem disclose_step (h : Shannon H) (b : DisclosureBound d potential)
    (ind : Independent H raw) (inv : Invariant H raw src W)
    (hx : raw x) (hp : ∀ a, P a → raw a) (new : ¬ P x) (dst : A → V) :
    demand H src dst W d x ≤
      potential (state H raw src W P) - potential (state H raw src W (insert x P)) := by
  have below := OrderedRing.mul_le_mul_of_nonneg_left
    (ind.info_le h hx hp new (W (dst x))) (b.nonneg (src x) (dst x))
  have up := b.strip (src x) (dst x)
    (fun C => info H x P (outside W C)) (fun z => info H x P (W z)) _ _
    (fun _ => h.info_nonneg _ _ _) (fun _ => h.info_nonneg _ _ _)
    (fun _ z hz => h.info_mono _ _ _ _ (fun _ ha => ⟨z, hz, ha⟩))
    (disclose h ind inv hx hp new) (disclose_local h ind inv hx hp new)
  unfold demand
  grind

theorem disclose_total (h : Shannon H) (b : DisclosureBound d potential)
    (ind : Independent H raw) (inv : Invariant H raw src W)
    (dst : A → V) (xs : List A) (nd : xs.Nodup)
    (all : ∀ a, raw a ↔ P a ∨ a ∈ xs)
    (fresh : ∀ a, a ∈ xs → ¬ P a) :
    (xs.map (demand H src dst W d)).sum ≤
      potential (state H raw src W P) - potential (fun _ => 0) := by
  induction xs generalizing P with
  | nil =>
    have eq : P = raw := by
      funext a
      apply propext
      simpa using (all a).symm
    rw [eq, state_end h inv, List.map_nil, List.sum_nil]
    grind
  | cons x xs ih =>
    have head : raw x := (all x).mpr (.inr List.mem_cons_self)
    have sub : ∀ a, P a → raw a := fun a ha => (all a).mpr (.inl ha)
    have up := disclose_step h b ind inv head sub (fresh x List.mem_cons_self) dst
    obtain ⟨miss, nd'⟩ := List.nodup_cons.mp nd
    have cover : ∀ a, raw a ↔ insert x P a ∨ a ∈ xs := by
      intro a
      rw [all a, List.mem_cons]
      unfold insert
      grind
    have tail := ih nd' cover (by
      intro a ha eq
      rcases eq with rfl | ha'
      · exact miss ha
      · exact fresh a (List.mem_cons_of_mem _ ha) ha')
    rw [List.map_cons, List.sum_cons]
    grind

end K33e.Protocol
