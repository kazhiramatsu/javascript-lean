import Test262AsyncReentryQueue

/-!
The script executes before any microtask. Each fresh capability is
allocated before subscriptions are attached. An empty next completes
in this turn, while an empty return starts AsyncGeneratorAwaitReturn.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open AsyncGeneratorQueue (Request Response beginRequest)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

/-- There are no cross-realm objects or callable proxies in this profile.
    All request methods use a fresh native promise capability. -/
def instanceOfPromise : Async.Value → Bool
  | .promise _ => true
  | _ => false

def watch (id dst : Nat) (task : Task) : List Op :=
  [.alloc,.on id task,.alloc,.on dst (.report (dst+1))]

def protect (id dst : Nat) (task : Task) (inner : Bool) : List Op :=
  [.alloc,.on id task,.alloc,.on dst (.rescue inner (dst+1))]

def firstRequest (req : Request) (heap : GeneratorMeta.Store) : Transition := do
  let init : Actor := {phase := .draining,queue := ({} : Buffer).push 0,heap := heap}
  let (s,ops) ← finish init 1 0 (beginRequest 0 (.start .empty) req)
  pure (s,.alloc::ops)

def initialInstance (a : Actor) : Actor :=
  {a with checks := a.checks ++ [instanceOfPromise (.promise 0)]}

def onEmpty (method : Simple) (inspect : Bool) : Transition := do
  let (a,ops) ← firstRequest method.request {extra := ()}
  if inspect then
    let dst := if a.phase = .completed then 1 else 2
    pure (a,ops ++ watch 0 dst (.inspect dst))
  else pure (initialInstance a,ops)

def onThrow (text : Values.Text) : Transition := do
  let (a,ops) ← firstRequest (.raise (.fresh false)) (errorHeap text)
  pure (initialInstance a,ops ++ watch 0 1 (.inspect 1))

def enters (i : Interrupt) : Actor × List Op × Nat :=
  let both := (({} : Buffer).push 0).push 1
  match i with
  | .returning .. =>
    -- Register the return handler before setting valueisset.
    ({queue := both,ready := true},protect 1 2 (.middle 2) true,4)
  | .throwing .. =>
    ({queue := both},[.alloc,.on 1 (.middle 2)],3)

def nested (first : Datum) (inner : Interrupt) : Transition := do
  let ⟨.pause (.scalar v) k,none⟩ :=
    beginRequest 0 (.start (.one first .propagate)) .next | none
  let (a,ops,fresh) := enters inner
  pure (a,[.alloc,.alloc] ++ ops ++ waitOps fresh 0 v k ++
    protect 0 (fresh+1) (.first (fresh+1)) false)

def start : Program → Transition
  | .one method inspect => onEmpty method inspect
  | .message text => onThrow text
  | .nested first i .. => nested first i

theorem starts_empty {p : Program} {s : Actor} {ops : List Op}
    (h : start p = some (s,ops)) :
    s.history = [] ∧ s.queue.Ordered ∧ ∃ rest,ops = .alloc::rest := by
  cases p with
  | one method inspect =>
    cases method <;> cases inspect <;> cases h <;> exact ⟨rfl,rfl,_,rfl⟩
  | message _ => cases h; exact ⟨rfl,rfl,_,rfl⟩
  | nested _ i _ _ _ => cases i <;> cases h <;> exact ⟨rfl,rfl,_,rfl⟩

theorem queued_before_yield (v : Datum) (i : Interrupt) :
    ∃ s ops, nested v i = some (s,ops) ∧ s.phase = .executing ∧
      s.queue.pending = [0,1] ∧ s.queue.delivered = [] ∧
      s.order = 0 ∧ s.checks = [] ∧ s.reports = [] := by
  cases i <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem empty_next (heap : GeneratorMeta.Store) :
    ∃ s, firstRequest .next heap = some (s,[.alloc,.settle 0 (ended.result 0)]) ∧
      s.phase = .completed ∧ s.queue.delivered = [(0,ended)] := ⟨_,rfl,rfl,rfl⟩

theorem empty_return (heap : GeneratorMeta.Store) (v : Datum) :
    ∃ s, firstRequest (.ret v) heap = some (s,.alloc :: waitOps 1 0 v .finish) ∧
      s.phase = .draining ∧ s.queue.pending = [0] ∧ s.queue.delivered = [] :=
  ⟨_,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncReentry
