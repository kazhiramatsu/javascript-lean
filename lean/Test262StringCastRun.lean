import Test262StringCastDispatch

/-! A closed sequence of assignments, checks and counter resets.
Caught exceptions preserve the actual heap for later commands. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open Values (Number)

inductive Statement where
  | assign (name : String) (init : Initializer)
  | zero (name : String)
  | count (name : String) (expected : Nat)
  | run (action : Application) (goal : Goal)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (x : Frame) : Statement → Option Frame
  | .assign name expr => do
    let (v,t) ← load x expr
    return t.write name v
  | .zero name => some (x.zero name)
  | .count name expected =>
    if x.heap.extra.count name = expected ∧
        x.heap.extra.read name = some (.primitive (.number (.ofNat expected)))
    then some x else none
  | .run a goal => compare x a goal

inductive Step (x : Frame) : Statement → Frame → Prop where
  | assign : Initialized x expr v t →
      (t.write name v).heap.extra.read name = some v →
      Step x (.assign name expr) (t.write name v)
  | zero : (x.zero name).heap.extra.count name = 0 →
      (∀ other, other ≠ name →
        (x.zero name).heap.extra.count other = x.heap.extra.count other) →
      Step x (.zero name) (x.zero name)
  | count : x.heap.extra.count name = expected →
      x.heap.extra.read name = some (.primitive (.number (.ofNat expected))) →
      Step x (.count name expected) x
  | run : Compared x a goal t → Step x (.run a goal) t

theorem stepped (ok : step x statement = some t) : Step x statement t := by
  cases statement with
  | assign =>
    obtain ⟨⟨v,y⟩,init,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .assign (initialized init) (read_back ..)
  | zero =>
    cases ok
    exact .zero (reset ..) (fun _ ne => others x ne)
  | count =>
    rw [step] at ok
    split at ok
    next good => cases ok; exact .count good.1 good.2
    next => cases ok
  | run => exact .run (compared ok)

def run : Program → Frame → Option Frame
  | [],x => some x
  | a :: rest,x => do run rest (← step x a)

inductive Runs : Program → Frame → Frame → Prop
  | done : Runs [] x x
  | next : Step x a y → Runs rest y t → Runs (a :: rest) x t

theorem runs (ok : run p x = some t) : Runs p x t := by
  induction p generalizing x with
  | nil => cases ok; exact .done
  | cons _ _ ih =>
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped hit) (ih tail)

def invokedCall : Statement → Bool
  | .run .. => true
  | _ => false

def check (p : Program) := p.any invokedCall && (run p {}).isSome

def Verified (p : Program) :=
  StringReplace.Listed .all ∧ p.any invokedCall = true ∧ ∃ t, Runs p {} t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨active,success⟩ := (Bool.and_eq_true ..).mp ok
  cases hit : run p {} with
  | none => rw [hit] at success;cases success
  | some t => exact ⟨StringReplace.listed _,active,t,runs hit⟩

end JsProof.Test262.StringCast
