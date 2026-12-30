import Test262ErmOrderStart

/-!
Observe an empty completion or dispose one async resource and query the disposed accessor on resumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmState
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmLocal (Resource)
open ResourceEffect.Jobs (seed tick Step)

/-- Continuations in the harness consume the head of the same queue
    as disposal callbacks. A rejection is preserved by this operation. -/
def fire (s : State) (task : Task) : Option (Async.Outcome × State) := do
  let (ix,r) :: tail := s.jobs.queue | none
  guard (ResourceQueue.handler s.handlers ix = some task)
  return (r,pop s tail task)

theorem fired {s task r t} (ok : fire s task = some (r,t)) :
    ∃ i tail, s.jobs.queue = (i,r)::tail ∧ ResourceQueue.handler s.handlers i = some task ∧
      t = pop s tail task := by
  cases order : s.jobs.queue with
  | nil => rw [fire,order] at ok; cases ok
  | cons head tail =>
    obtain ⟨i,x⟩ := head
    rw [fire,order] at ok
    obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact ⟨i,tail,rfl,gate.mp hit,rfl⟩

def returned (s : State) (task : Task) : Option State := do
  let (r,t) ← fire s task
  guard (r = success)
  return t

theorem fulfilled {s task t} (ok : returned s task = some t) :
    fire s task = some (success,t) := by
  obtain ⟨⟨r,u⟩,entry,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  rw [gate.mp hit] at entry
  exact entry

abbrev lex := ErmLocal.lex

inductive Program where
  | empty
  | getters (x : Resource) (closed : Bool) (y : Resource) (live : Bool)
  deriving Repr, Lean.ToExpr

def Program.schedule : Program → List Task
  | .empty => [.complete 1,.complete 0,.observe]
  | .getters .. => [.dispose 2,.complete 1,.relay 0,.complete 0,.observe]

def Program.first : Program → Option Resource
  | .empty => none
  | .getters x .. => some x

def names : Option Resource → List String
  | none => ["stack"]
  | some _ => ["stack","disposable"]

def ops (r : Option Resource) : List ResourceEffect.Op :=
  ErmLocal.stack .async :: match r with
    | none => []
    | some v => [v.bind .async "disposable",ErmLocal.useName "disposable"]

def enter (h : World) (r : Option Resource) : Option Frame :=
  ErmLocal.runLocal .async (names r) (ops r) h

def caller := (promise ErmOrder.root.2).2

def prepare (p : Program) (m : Machine) : Option Machine := do
  let a ← subscribe m.queue 2 (.complete 1)
  let b ← subscribe a 1 (if p.first.isSome then .relay 0 else .complete 0)
  let t ← subscribe b 0 .observe
  return {m with queue := t}

def wait (p : Program) (env : Env) (m : Machine) : Option State := do
  let n ← if p.first.isSome then tick env m else some m
  guard n.suspended.isNone
  let t ← returned n.queue (.complete 1)
  match p with
  | .empty => some t
  | .getters _ b _ _ =>
    ErmOrder.getter env t "stack" b
    pure t

end JsProof.Test262.ErmState
