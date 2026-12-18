import Metrics.Packet

/-!
# From pointwise deterministic protocols to ordered packet traces

Inputs remain independent under arbitrary selections by packet.
The local information preceding event t contains all received symbols at
times j < t. In particular an event cannot rely on its own transmission.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

def input (g : Diagram) (i : ℕ) : Packet := ⟨g.src i,g.dst i,g.value i⟩
def event (g : Diagram) (i : ℕ) : Packet :=
  ⟨g.sender (g.dir i),g.receiver (g.dir i),g.payload i⟩
def sources (g : Diagram) : Tape := g.ids.map (input g)
def wire (g : Diagram) : Tape := (List.range g.length).map (event g)

variable {Ω : Type} {g : Diagram} {v : ℕ → Ω → ℕ}

private theorem source_selection (P : Packet → Prop) (l : List ℕ) :
    see P (l.map (input g)) =
      Data.collect g.value (fun i => decide (P (input g i))) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,see,ih,Data.collect]
    by_cases h : P (input g i) <;> simp only [h,decide_true,decide_false,if_true,if_false,
      Bool.false_eq_true]
    rfl

private theorem observed {x y : Ω} {p : Tape} {P : Packet → Prop} {a : Packet}
    (h : agree v (see P p) x y) (ha : a ∈ p) (yes : P a) :
    agree v a.msg x y := by
  induction ha with
  | head =>
    rw [see,if_pos yes,agree_join] at h
    exact h.1
  | tail _ _ ih =>
    rw [see,agree_join] at h
    exact ih h.2

private theorem time_mem {t : ℕ} (ht : t < g.length) :
    (wire g)[t]? = some (event g t) := by
  rw [wire,List.getElem?_eq_getElem (by simpa using ht)]
  simp

private theorem seen {x y : Ω} {p : Tape} {u t : ℕ}
    (mem : ∀ j < t, event g j ∈ p)
    (h : agree v (view (sources g) p u) x y) :
    (∀ i ∈ g.ids, g.src i = u → agree v (g.value i) x y) ∧
    (∀ j < t, g.receiver (g.dir j) = u → agree v (g.payload j) x y) := by
  rw [view,agree_join] at h
  constructor
  · intro i hi here
    exact observed h.1 (List.mem_map_of_mem (f := input g) hi) here
  · intro j hj recv
    exact observed h.2 (mem j hj) (Or.inr recv)

variable [Fintype Ω] {μ : Law Ω}

/-- The entropy variables are the original observations, without
compressing the symbols or assuming any certificate identities. -/
theorem source_code (run : Executes g μ v) : Code (ent μ v) (sources g) (wire g) where
  laws := ent_laws μ v
  ind := by
    intro P
    let K := fun i => decide (P (input g i))
    have aux := run.inputs K
    rw [Diagram.given_eq] at aux
    rw [sources,source_selection]
    change ent μ v (Data.collect g.value K g.ids) =
      bill g.ids (flag K) (fun i => ent μ v (g.value i)) at aux
    rw [aux]
    unfold bill total
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases h : P (input g i) <;>
      simp [K,flag,bitVal,h]
    rfl
  send := by
    intro l a r eq
    have ht : l.length < g.length := by
      have len := congrArg List.length eq
      simp only [wire,List.length_map,List.length_range,List.length_append,List.length_cons] at len
      omega
    have at_t := time_mem ht
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self] at at_t
    have ha : a = event g l.length := Option.some.inj at_t
    rw [ha]
    apply ent_known
    intro x y h
    have mem (j : ℕ) (hj : j < l.length) : event g j ∈ l := by
      have at_j := time_mem (hj.trans ht)
      rw [eq,List.getElem?_append_left hj] at at_j
      exact List.mem_of_getElem? at_j
    have localInfo := seen mem h
    exact run.send _ ht x y localInfo.1 localInfo.2
  read := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    apply ent_known
    intro x y h
    have localInfo := seen (p := wire g) (t := g.length)
      (fun _ hj => List.mem_of_getElem? (time_mem hj)) h
    exact run.decode _ hi x y localInfo.1 localInfo.2

#print axioms source_code
end PaperTools.Net
