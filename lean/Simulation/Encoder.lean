import Contraction.Operational

/-!
# Executable local codes on a quotient network

A successful trace describes only certain rows of the message table.
We factor each local action through its visible inputs and extend it
arbitrarily off those rows. The actual evaluation uses two separate
endpoint memories. On each retained direction only the bounded wire
index crosses the link. The signal remembered by the receiver is
computed there, not copied from the sender or the successful trace.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Diagram NCC41.Paper.Bound

variable {A : Type} {g : Diagram} {a : Child ℝ} {D : ℕ → Finset A}
  {S : (ℕ → A) → Prop} {wires : ℕ → ℕ} {tag : ℕ → (ℕ → A) → ℕ}
  {mem : ℕ → (ℕ → A) → A} {rates : ℕ → ℝ} {n : ℕ} {d : ℝ}

abbrev LocalInput (A : Type) := (ℕ → A) × (ℕ → A)

/-- Mask both arrays. Inaccessible sources, unrelated events and all
future events have the same fixed padding value. -/
def visible (g : Diagram) (a : Child ℝ) (a₀ : A) (t b : ℕ)
    (w prev : ℕ → A) : LocalInput A :=
  (fun i => if i ∈ g.ids ∧ a.block (node (g.src i)) = b then w i else a₀,
   fun j => if j < t ∧ g.dir j ∈ a.boundary b then prev j else a₀)

def onRow (g : Diagram) (a : Child ℝ) (a₀ : A) (mem : ℕ → (ℕ → A) → A)
    (t b : ℕ) (w : ℕ → A) :=
  visible g a a₀ t b w (fun j => mem j w)

theorem onRow_eq {a₀ : A} {t b : ℕ} {w w' : ℕ → A} :
    onRow g a a₀ mem t b w = onRow g a a₀ mem t b w' ↔ viewEq g a mem t b w w' := by
  constructor
  · intro h
    constructor
    · intro i hi loc
      have hs := congrFun (congrArg Prod.fst h) i
      simpa [onRow,visible,hi,loc] using hs
    · intro j hj edge
      have ht := congrFun (congrArg Prod.snd h) j
      simpa [onRow,visible,hj,edge] using ht
  · intro h
    apply Prod.ext
    · funext i
      change (if i ∈ g.ids ∧ a.block (node (g.src i)) = b then w i else a₀) =
        (if i ∈ g.ids ∧ a.block (node (g.src i)) = b then w' i else a₀)
      split
      · rename_i p; exact h.1 i p.1 p.2
      · rfl
    · funext j
      change (if j < t ∧ g.dir j ∈ a.boundary b then mem j w else a₀) =
        (if j < t ∧ g.dir j ∈ a.boundary b then mem j w' else a₀)
      split
      · rename_i p; exact h.2 j p.1 p.2
      · rfl

def tx (g : Diagram) (a : Child ℝ) (t : ℕ) := a.block (node (g.sender (g.dir t)))
def rx (g : Diagram) (a : Child ℝ) (t : ℕ) := a.block (node (g.receiver (g.dir t)))

/-- Total deterministic functions, including on histories produced after
a failed simulation. Internal directions carry no message at all. -/
structure Machine (A : Type) (g : Diagram) (a : Child ℝ) (wires : ℕ → ℕ) where
  defaultValue : A
  send : ∀ t < g.length, g.dir t ∈ a.dirs → LocalInput A → Fin (wires t) × A
  recv : ∀ t < g.length, g.dir t ∈ a.dirs → LocalInput A → Fin (wires t) → A
  decode : ℕ → LocalInput A → A

/-- The table is used as a specification, not as input to an action. -/
structure Implements (M : Machine A g a wires) (D : ℕ → Finset A)
    (S : (ℕ → A) → Prop) (tag : ℕ → (ℕ → A) → ℕ) (mem : ℕ → (ℕ → A) → A) : Prop where
  send : ∀ t (ht : t < g.length) (hd : g.dir t ∈ a.dirs) w, S w → valid g D w →
    let result := M.send t ht hd (onRow g a M.defaultValue mem t (tx g a t) w)
    result.1.val = tag t w ∧ result.2 = mem t w
  recv : ∀ t (ht : t < g.length) (hd : g.dir t ∈ a.dirs) w, S w → valid g D w →
    ∀ m : Fin (wires t), m.val = tag t w →
    M.recv t ht hd (onRow g a M.defaultValue mem t (rx g a t) w) m = mem t w
  decode : ∀ i ∈ g.ids, ∀ w, S w → valid g D w →
    M.decode i (onRow g a M.defaultValue mem g.length (a.block (node (g.dst i))) w) = w i

private def lookup {U V W : Type} (fallback : W) (key : U → V) (out : U → W) (v : V) : W :=
  if h : ∃ u, key u = v then out h.choose else fallback

private theorem lookup_eq {U V W : Type} (fallback : W) (key : U → V) (out : U → W)
    (unique : ∀ u v, key u = key v → out u = out v) (u : U) :
    lookup fallback key out (key u) = out u := by
  have h : ∃ s, key s = key u := ⟨u,rfl⟩
  rw [lookup, dif_pos h]
  exact unique _ _ h.choose_spec

theorem executable (a₀ : A) (load : permittedLoad g a rates n d wires)
    (tr : Trace g a D S wires tag mem) :
    ∃ M : Machine A g a wires, M.defaultValue = a₀ ∧ Implements M D S tag mem := by
  let R := {w : ℕ → A // S w ∧ valid g D w}
  let obs := fun t b (u : R) => onRow g a a₀ mem t b u.val
  let label := fun t (ht : t < g.length) (hd : g.dir t ∈ a.dirs) (u : R) =>
    (⟨tag t u.val, tr.fits t ht hd u.val u.property.1 u.property.2⟩ : Fin (wires t))
  let out := fun t (ht : t < g.length) (hd : g.dir t ∈ a.dirs) (u : R) =>
    (label t ht hd u, mem t u.val)
  let key := fun t (ht : t < g.length) (hd : g.dir t ∈ a.dirs) (u : R) =>
    (obs t (rx g a t) u, label t ht hd u)
  let M : Machine A g a wires := {
    defaultValue := a₀
    send := fun t ht hd => lookup (⟨0, (load t ht hd).1⟩, a₀)
      (obs t (tx g a t)) (out t ht hd)
    recv := fun t ht hd z m =>
      lookup a₀ (key t ht hd) (fun u => mem t u.val) (z,m)
    decode := fun i => lookup a₀ (obs g.length (a.block (node (g.dst i)))) (fun u => u.val i) }
  refine ⟨M, rfl, ?_⟩
  constructor
  · intro t ht hd w sw vw
    let u : R := ⟨w,sw,vw⟩
    have uniq (v u : R) (eq : obs t (tx g a t) v = obs t (tx g a t) u) :
        out t ht hd v = out t ht hd u := by
      have val := tr.send t ht hd _ _ v.property.1 u.property.1 v.property.2 u.property.2
        (onRow_eq.mp eq)
      exact Prod.ext (Fin.ext val.1) val.2
    have hs : M.send t ht hd (onRow g a M.defaultValue mem t (tx g a t) w) = out t ht hd u :=
      lookup_eq (⟨0,(load t ht hd).1⟩,a₀) _ _ uniq u
    rw [hs]
    exact ⟨rfl,rfl⟩
  · intro t ht hd w sw vw m eq
    let u : R := ⟨w,sw,vw⟩
    have uniq (v u : R) (e : key t ht hd v = key t ht hd u) : mem t v.val = mem t u.val :=
      tr.recv t ht hd _ _ v.property.1 u.property.1 v.property.2 u.property.2
        (onRow_eq.mp (congrArg Prod.fst e)) (congrArg Fin.val (congrArg Prod.snd e))
    have hm : m = label t ht hd u := Fin.ext eq
    rw [hm]
    exact lookup_eq a₀ (key t ht hd) (fun v => mem t v.val) uniq u
  · intro i hi w sw vw
    apply lookup_eq a₀ (obs g.length (a.block (node (g.dst i)))) (fun u => u.val i)
      _ (⟨w,sw,vw⟩ : R)
    intro v u eq
    exact tr.decode i hi _ _ v.property.1 u.property.1 v.property.2 u.property.2 (onRow_eq.mp eq)

namespace Machine
variable (M : Machine A g a wires)

/-- One row of memory per block, one entry per time. State at t contains
only the writes at slots strictly before t. -/
def run (w : ℕ → A) : ℕ → ℕ → ℕ → A
  | 0 => fun _ _ => M.defaultValue
  | t + 1 =>
    let old := run w t
    if ht : t < g.length then
      if hd : g.dir t ∈ a.dirs then
        let src := visible g a M.defaultValue t (tx g a t) w (old (tx g a t))
        let dst := visible g a M.defaultValue t (rx g a t) w (old (rx g a t))
        let out := M.send t ht hd src
        let received := M.recv t ht hd dst out.1
        fun b j => if j = t then
            if b = tx g a t then out.2
            else if b = rx g a t then received else M.defaultValue
          else old b j
      else old
    else old

def state (w : ℕ → A) (t b : ℕ) : LocalInput A :=
  visible g a M.defaultValue t b w (M.run w t b)

/-- The actual wire contents, computed without access to mem or tag. -/
def wire (w : ℕ → A) (t : ℕ) (ht : t < g.length) (hd : g.dir t ∈ a.dirs) :
    Fin (wires t) :=
  (M.send t ht hd (M.state w t (tx g a t))).1

def output (w : ℕ → A) (i : ℕ) : A :=
  M.decode i (M.state w g.length (a.block (node (g.dst i))))

def correct (w : ℕ → A) : Prop := ∀ i ∈ g.ids, M.output w i = w i

end Machine

namespace Implements
variable {M : Machine A g a wires} (tr : Implements M D S tag mem)
    (geo : Geometry g a) {w : ℕ → A} (sw : S w) (vw : valid g D w)

private theorem state_eq_of_run (t b : ℕ)
    (past : ∀ j < t, g.dir j ∈ a.boundary b → M.run w t b j = mem j w) :
    M.state w t b = onRow g a M.defaultValue mem t b w := by
  refine Prod.ext rfl ?_
  funext j
  simp only [Machine.state,onRow,visible]
  split
  · rename_i h; exact past _ h.1 h.2
  · rfl

include tr geo sw vw

/-- Every local write along a successful row is reproduced by induction.
Nonincident slots are never read and need no correctness invariant. -/
theorem run_eq (t : ℕ) (ht : t ≤ g.length) :
    ∀ b j, j < t → g.dir j ∈ a.boundary b → M.run w t b j = mem j w := by
  induction t with
  | zero => intro _ _ hj _; exact (Nat.not_lt_zero _ hj).elim
  | succ t ih =>
    have lt : t < g.length := ht
    have prev := ih lt.le
    intro b j hj hbj
    by_cases now : j = t
    · subst j
      obtain ⟨hd,side⟩ := (geo.boundary b (g.dir t)).mp hbj
      have src := state_eq_of_run (M := M) (w := w) (mem := mem) t (tx g a t) (prev _)
      have dst := state_eq_of_run (M := M) (w := w) (mem := mem) t (rx g a t) (prev _)
      have out := tr.send t lt hd w sw vw
      rw [← src] at out
      have recv := tr.recv t lt hd w sw vw _ out.1
      rw [← dst] at recv
      rw [Machine.run]
      simp only [dif_pos lt,dif_pos hd,if_true]
      split
      · exact out.2
      · rename_i other
        have rhs : b = rx g a t :=
          (side.resolve_left (fun f => other f.symm)).symm
        rw [if_pos rhs]
        exact recv
    · have before : j < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) now
      rw [Machine.run]
      by_cases hd : g.dir t ∈ a.dirs
      · simp only [dif_pos lt,dif_pos hd,if_neg now,prev b j before hbj]
      · simp only [dif_pos lt,dif_neg hd,prev b j before hbj]

theorem state_eq (t b : ℕ) (ht : t ≤ g.length) :
    M.state w t b = onRow g a M.defaultValue mem t b w :=
  state_eq_of_run t b (tr.run_eq geo sw vw t ht b)

theorem wire_eq (t : ℕ) (ht : t < g.length) (hd : g.dir t ∈ a.dirs) :
    (M.wire w t ht hd).val = tag t w := by
  rw [Machine.wire, tr.state_eq geo sw vw _ _ ht.le]
  exact (tr.send t ht hd w sw vw).1

theorem evaluate : M.correct w := by
  intro i hi
  rw [Machine.output, tr.state_eq geo sw vw _ _ le_rfl]
  exact tr.decode i hi w sw vw

end Implements

private theorem avg_valid [Fintype A] (D : ℕ → Finset A) (ne : ∀ i, (D i).Nonempty)
    {f f' : (ℕ → A) → ℝ} (lt : ∀ w, valid g D w → f w ≤ f' w) (J : List ℕ)
    (v : ℕ → A) (hv : ∀ i ∈ g.ids, i ∉ J → v i ∈ D i) :
    average (fun i => uniform (D i) (ne i)) f J v ≤
      average (fun i => uniform (D i) (ne i)) f' J v := by
  induction J generalizing v with
  | nil => exact lt v (fun i hi => hv i hi (List.not_mem_nil))
  | cons i J ih =>
    rw [average, average]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ D i
    · apply mul_le_mul_of_nonneg_left _ ((uniform _ (ne i)).nonneg x)
      apply ih
      intro j hj out
      by_cases eq : j = i
      · subst j; simpa using hx
      rw [Function.update_of_ne eq]
      exact hv j hj (fun h => (List.mem_cons.mp h).elim eq out)
    · simp [uniform,hx]

/-- A direct operational formulation. Only the functions of the machine
and its actual average decoding error appear, with no trace, success set,
or auxiliary transcript in the statement. -/
def ExecutableBlock (g : Diagram) (a : Child ℝ) (r rates : ℕ → ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (D : ℕ → Finset A) (h : ∀ i, (D i).Nonempty)
    (v₀ : ℕ → A) (wires : ℕ → ℕ) (M : Machine A g a wires),
    (∀ i ∈ g.ids, (n:ℝ) * (r i - d) ≤ Real.log (D i).card / Real.log 2) ∧
    permittedLoad g a rates n d wires ∧
    average (fun i => uniform (D i) (h i)) (error M.correct) g.ids v₀ ≤ e

theorem Block.executable {r : ℕ → ℝ} {e : ℝ} (bl : Block g a r rates n d e)
    (geo : Geometry g a) : ExecutableBlock g a r rates n d e := by
  obtain ⟨A,fin,D,h,v,S,wires,tag,mem,rate,load,tr,cost⟩ := bl
  obtain ⟨M,_,ok⟩ := PaperTools.Feedback.executable (v 0) load tr
  refine ⟨A,fin,D,h,v,wires,M,rate,load,?_⟩
  apply le_trans _ cost
  apply avg_valid D h _ _ _ (fun _ hi out => (out hi).elim)
  intro w good
  by_cases hs : S w
  · simp [error,hs,ok.evaluate geo hs good]
  · unfold error
    rw [if_neg hs]
    split <;> simp

/-- A lower bound referring only to total deterministic local functions and
the error of their chronological execution on independent uniform messages. -/
def ExecutableLower (base : Diagram) (a : Child ℝ) : Prop :=
  ∀ g, Pairing.SameGraph base g → ∀ r rates : ℕ → ℝ,
    (∀ i ∈ g.ids, 0 ≤ r i) →
    (∀ t < g.length, g.dir t ∈ a.dirs → 0 ≤ rates t) →
    (∀ d e : ℝ, 0 < d → 0 < e → ∀ᶠ n : ℕ in Filter.atTop,
      ExecutableBlock g a r rates n d e) →
    bill g.ids a.coeff r ≤
      bill a.dirs a.price (totalRate g rates)

/-- Any lower bound for the directly executable model also applies to
the traces used in the feedback construction. -/
theorem ExecutableLower.vanishing {base : Diagram} (lower : ExecutableLower base a)
    (geo : Geometry base a) : VanishingLower base a := by
  intro g same r rates hr ht blocks
  have ge : Geometry g a := {
    unique := geo.unique
    directions := by simpa only [same.arcs,same.sender,same.receiver] using geo.directions
    boundary := by simpa only [same.sender,same.receiver] using geo.boundary
    source := by simpa only [same.ids,same.sender,same.src] using geo.source }
  apply lower g same r rates hr ht
  intro d e hd he
  exact (blocks d e hd he).mono (fun _ b => b.executable ge)

#print axioms executable
#print axioms Implements.wire_eq
#print axioms Implements.evaluate
#print axioms Block.executable
#print axioms ExecutableLower.vanishing
end PaperTools.Feedback
end
