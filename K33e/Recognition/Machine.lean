import K33e.Recognition.Width

/-!
# Input and deterministic subroutines

The input is a vertex count followed by adjacency records in any order.
One record stores the current vertex and its neighbor. Empty rows add no
records. A dense input is accepted by the size test before the stream
is materialized. Input validity is a promise, never queried by a program.

The imported algorithms are specified by *finite code* in a clocked RAM
model. A dispatch reads or updates a constant number of words. For a
fixed program the word size is O(log (n + 2)). RAM memory is modeled by a
function with point updates. Lean evaluation time is not the cost model.
-/

namespace K33e.Recognition

abbrev Arc := ℕ × ℕ

structure Input where
  n : ℕ
  arcs : List Arc
deriving Repr

def Network.input (G : Network) : Input :=
  let es := List.ofFn (fun i => ((G.ends i).1.val, (G.ends i).2.val))
  ⟨G.n, es ++ es.map Prod.swap⟩

def Valid (G : Network) (x : Input) : Prop :=
  x.n = G.n ∧ x.arcs.Perm G.input.arcs

theorem valid_input (G : Network) : Valid G G.input := ⟨rfl, .refl _⟩

theorem Valid.size {G : Network} {x : Input} (h : Valid G x) : x.arcs.length = 2 * G.m := by
  rw [h.2.length_eq]
  simp [Network.input, two_mul]

/-- The array is built only in the sparse branch. -/
structure Data where
  n : ℕ
  arcs : Array Arc

def Input.materialize (x : Input) : Data := ⟨x.n, x.arcs.toArray⟩

namespace RAM

/-- Register arguments and jump targets are literal indices. Branches
jump on zero and otherwise advance to the next instruction. -/
inductive Op where
  | const (d value : ℕ)
  | vertices (d : ℕ)
  | count (d : ℕ)
  | source (d i : ℕ)
  | target (d i : ℕ)
  | load (d i : ℕ)
  | store (i s : ℕ)
  | add (d i j : ℕ)
  | sub (d i j : ℕ)
  | mul (d i j : ℕ)
  | branch (i dest : ℕ)
  | jump (dest : ℕ)
  | stop (answer : Bool)
deriving Repr

structure Machine where
  code : Array Op
  exponent : ℕ
  clock : ℕ
deriving Repr

structure State where
  pc : ℕ
  mem : ℕ → ℕ

def start : State := ⟨0, fun _ => 0⟩

/-- Exactly one instruction dispatch. Out-of-bounds reads return zero. -/
def step (code : Array Op) (x : Data) (modulus : ℕ) (s : State) : Bool ⊕ State :=
  let m := s.mem
  let advance (d a : ℕ) : Bool ⊕ State :=
    .inr ⟨s.pc + 1, fun i => if i = d then a % modulus else m i⟩
  match code[s.pc]? with
  | none => .inl false
  | some op =>
    match op with
    | .const d a => advance d a
    | .vertices d => advance d x.n
    | .count d => advance d x.arcs.size
    | .source d i => advance d (x.arcs[m i]?.getD (0, 0)).1
    | .target d i => advance d (x.arcs[m i]?.getD (0, 0)).2
    | .load d i => advance d (m (m i))
    | .store i r => advance (m i) (m r)
    | .add d i j => advance d (m i + m j)
    | .sub d i j => advance d (m i - m j)
    | .mul d i j => advance d (m i * m j)
    | .branch i dest => .inr ⟨if m i = 0 then dest else s.pc + 1, m⟩
    | .jump dest => .inr ⟨dest, m⟩
    | .stop b => .inl b

/-- The second component counts the instructions actually issued.
Timeout is distinct from returning false. -/
def execute (code : Array Op) (x : Data) (modulus : ℕ) : ℕ → State → Option Bool × ℕ
  | 0, _ => (none, 0)
  | gas + 1, s =>
    match step code x modulus s with
    | .inl b => (some b, 1)
    | .inr t =>
      let r := execute code x modulus gas t
      (r.1, r.2 + 1)

theorem execute_bound (code : Array Op) (x : Data) (modulus gas : ℕ) (s : State) :
    (execute code x modulus gas s).2 ≤ gas := by
  induction gas generalizing s with
  | zero => exact le_rfl
  | succ gas ih =>
    rw [execute]
    split
    · exact Nat.succ_pos _
    · exact Nat.succ_le_succ (ih _)

def Machine.run (p : Machine) (x : Data) : Option Bool × ℕ :=
  execute p.code x ((x.n + 2) ^ (p.exponent + 2)) (p.clock * (x.n + 1)) start

theorem Machine.bound (p : Machine) (x : Data) : (p.run x).2 ≤ p.clock * (x.n + 1) :=
  execute_bound _ _ _ _ _

/-- Only a promised input must halt with a Boolean. No semantic predicate
is available to the RAM at run time. -/
def Solves (p : Machine) (promise test : Network → Prop) : Prop :=
  ∀ G x, Valid G x → promise G →
    ∃ b, (p.run x.materialize).1 = some b ∧ (b = true ↔ test G)

end RAM
end K33e.Recognition
