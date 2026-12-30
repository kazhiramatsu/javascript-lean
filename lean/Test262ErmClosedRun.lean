import Test262ErmClosedHarness

/-!
A closed stack rejects on resumption. Test262 gets one successful $DONE after checking the rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmClosed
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

abbrev lex := ErmLocal.lex

def root := caller (ResourceEffect.realm .async)

structure Pending where
  env : Env
  state : State

def outcome : Option (Async.Promise Nat) → Option Async.Outcome
  | some (.settled r) => some r
  | _ => none

theorem outcome_iff {p r} : outcome p = some r ↔ p = some (.settled r) := by
  cases p with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some a =>
    cases a with
    | pending _ => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
    | settled s => exact ⟨by intro h; cases h; rfl,by intro h; cases h; rfl⟩

def start (op : Op) : Option Pending := do
  guard (load .async root.state.world 2 "ReferenceError" = some (.object 21))
  let f ← ErmLocal.runLocal .async op.names op.setup root.state.world
  let (ticket,m) ← ResourceEffect.Jobs.begin f.env (ResourceEffect.Jobs.seed f.heap) "stack"
  guard (m.suspended.isNone)
  guard (ticket.out = 3)
  guard (outcome (m.queue.jobs.lookup ticket.out) = some success)
  let task ← subscribe m.queue ticket.out (.dispose root.body)
  let s ← listen root 21 task
  return ⟨f.env,s⟩

/-- End state includes all the helper promises visible to the model.
    The unique reference error is forwarded intact through the bridge. -/
def schedule : List Task :=
  [.dispose 2,.adopt 6 1,.forward 4 5,.checkType 21 6,.forward 1 7,.complete 0,.observe]

def Post (e : ObjectId) (s : State) : Prop :=
  outcome (s.jobs.lookup 2) = some (.rejected (.object e)) ∧
  outcome (s.jobs.lookup 4) = some (.rejected (.object e)) ∧
  outcome (s.jobs.lookup 6) = some success ∧ outcome (s.jobs.lookup 1) = some success ∧
  outcome (s.jobs.lookup 0) = some success ∧ s.executed = schedule ∧
  s.finished = some success ∧ s.jobs.fresh = 8 ∧ s.jobs.queue = [] ∧ s.jobs.unhandled = []

instance (e : ObjectId) (s : State) : Decidable (Post e s) := by
  unfold Post
  infer_instance

def Brand (h : World) (e : ObjectId) (t : World) : Prop :=
  h.node e = none ∧ t.extra.errorData e = true ∧ t.node e = some {prototype := some 13} ∧
  load .async t e "constructor" = some (.object 21)

instance (h : World) (e : ObjectId) (t : World) : Decidable (Brand h e t) := by
  unfold Brand
  infer_instance

def finish (op : Op) (p : Pending) : Option State := do
  let t ← awake root.body p.state
  let h ← op.reject ⟨p.env,t.world⟩
  let (e,u) := ResourcePromise.makeError 13 h
  guard (Brand h e u)
  let a ← settle {t with world := u} root.body (.rejected (.object e))
  let b ← ResourceQueue.run 6 a
  guard (Post e b)
  return b

def run (op : Op) : Option State := (start op).bind (finish op)

end JsProof.Test262.ErmClosed
