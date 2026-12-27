import Test262FunctionMetadataProbe

/-!
The judge uses fresh identities and retains every change from each
property helper in order. Strict inequality and SameValue inequality
coincide when compared against a primitive string.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

-- Only command boundaries record events. Intermediate allocation
-- states contribute their stores and bindings to that boundary.
def carry (s after : State) : State := {after with events := s.events}

def record (s : State) (h : Store) (q : Request) (old : JSVal) : State :=
  ({s with h} : State).emit (.verified q.label old q.writable q.enumerable q.configurable)

def execute (s : State) : Command → Option State
  | .declare kind name init => do return carry s (← installBinding s kind name init)
  | .assign dest rhs => do return carry s (← assign s dest rhs)
  | .compare style p expected => do
    let (v,next) ← p.eval s []
    if v = textValue expected then none
    else return (carry s next).emit (.different style v expected)
  | .verify target spec => do
    let (.object id,next) ← target.eval s [] | none
    let (old,h) ← inspect next.h id spec
    return record (carry s next) h spec old

inductive Transition (s : State) : Command → State → Prop where
  | declare : installBinding s kind name init = some next →
      Transition s (.declare kind name init) (carry s next)
  | assign : FunctionMetadata.assign s dest rhs = some next →
      Transition s (.assign dest rhs) (carry s next)
  | compare {p : Path} {after : State} :
      p.eval s [] = some (v,after) → v ≠ textValue expected →
      Transition s (.compare style p expected) ((carry s after).emit (.different style v expected))
  | verify {id : ObjectId} {target : Expression} {after : State} :
      target.eval s [] = some (.object id,after) → Inspected after.h id q old h →
      Transition s (.verify target q) (record (carry s after) h q old)

theorem transition {s c next} (ok : execute s c = some next) : Transition s c next := by
  cases c with
  | declare =>
    rw [execute] at ok
    obtain ⟨_,ran,ok⟩ := splitBind ok
    cases ok
    exact .declare ran
  | assign =>
    rw [execute] at ok
    obtain ⟨_,ran,ok⟩ := splitBind ok
    cases ok
    exact .assign ran
  | compare style p expected =>
    rw [execute] at ok
    obtain ⟨⟨v,after⟩,read,ok⟩ := splitBind ok
    change (if v = textValue expected then none
      else some ((carry s after).emit (.different style v expected))) = some next at ok
    split at ok
    · cases ok
    · rename_i ne
      cases ok
      exact .compare read ne
  | verify =>
    rw [execute] at ok
    obtain ⟨⟨v,after⟩,read,ok⟩ := splitBind ok
    cases v with
    | primitive | symbol => cases ok
    | object id =>
      obtain ⟨⟨old,h⟩,checked,ok⟩ := splitBind ok
      cases ok
      exact .verify read (inspected checked)

def series (s : State) : List Command → Option State
  | [] => some s
  | c::rest => do series (← execute s c) rest

inductive Runs : State → List Command → State → Prop where
  | done : Runs s [] s
  | next : Transition s c middle → Runs middle rest final → Runs s (c::rest) final

theorem runs {s cs final} (ok : series s cs = some final) : Runs s cs final := by
  induction cs generalizing s with
  | nil => cases ok; exact .done
  | cons _ rest ih =>
    rw [series] at ok
    obtain ⟨_,first,tail⟩ := splitBind ok
    exact .next (transition first) (ih tail)

def Command.observations : Command → Nat
  | .verify .. | .compare .. => 1
  | _ => 0

def count : List Command → Nat
  | [] => 0
  | c::cs => c.observations + count cs

theorem Transition.observations {s c next} (ok : Transition s c next) :
    next.events.length = s.events.length + c.observations := by
  cases ok with
  | declare | assign => rfl
  | compare | verify => simp [State.emit,carry,record,Command.observations]

theorem Runs.observations {s cs final} (ok : Runs s cs final) :
    final.events.length = s.events.length + count cs := by
  induction ok with
  | done => rfl
  | next first _ ih => rw [count,ih,first.observations,Nat.add_assoc]
end JsProof.Test262.FunctionMetadata
