import Test262DynamicCycleVisit

/-!
ExecuteAsyncModule, AsyncModuleExecutionFulfilled and AsyncModuleExecutionRejected. Queue entries consume exactly the current head. Reject recursively records an error only on still-waiting parents and settles their installed capabilities. A previously completed successful member cannot be rewritten as rejected by that operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open ModuleDynamic (returned)
open Objects.Assign (bind_some_iff)

def notifyRoot (v : Vertex) (r : Async.Outcome) (s : State) : Option State := do
  let c := s.cell v
  match c.capability with
  | none => pure s
  | some id =>
    guard (c.root = some v)
    pure {s with tasks := ← s.tasks.settle id r}

-- Traverse every asynchronous parent. An already evaluated parent
-- with a prior failure receives no further settlement.
def reject (reason : Nat) : Nat → State → Vertex → Option State
  | 0,_,_ => none
  | fuel+1,s,v => do
    let c := s.cell v
    match c.status with
    | .done =>
      guard c.failure.isSome
      pure {s with skipped := s.skipped ++ [v]}
    | .waiting =>
      guard (c.order.isSome && c.failure.isNone)
      let t := s.put v {c with failure := some reason,status := .done,order := none}
      let u ← c.parents.foldlM (reject reason fuel) {t with rejected := s.rejected ++ [v]}
      notifyRoot v (rejected reason) u
    | _ => none

theorem reject_once {s v} (done : (State.cell s v).status = .done)
    (failed : (s.cell v).failure.isSome = true) (id n : Nat) :
    reject id (n+1) s v = some {s with skipped := s.skipped ++ [v]} := by
  rw [reject];dsimp only;rw [done,failed];rfl

theorem reject_successful {s v} (done : (State.cell s v).status = .done)
    (success : (s.cell v).failure = none) (id n : Nat) :
    reject id (n+1) s v = none := by
  rw [reject];dsimp only;rw [done,success];rfl

def lower (s : State) (v : Vertex) : Option (State × Option Vertex) := do
  let c := s.cell v
  let root ← c.root
  if (s.cell root).failure.isSome then pure (s,none)
  else
    guard (c.status = .waiting)
    guard (c.failure.isNone && c.order.isSome)
    let n+1 := c.pending | none
    let t := s.put v {c with pending := n}
    return (t,if n = 0 then some v else none)

-- This positive fragment accepts at most one ready ancestor at a
-- time. Parallel ready ancestors or non-TLA parent execution would
-- require additional scheduling rules and therefore fail closed.
def gather (prior : State × Option Vertex) (v : Vertex) : Option (State × Option Vertex) := do
  let (s,ready) := prior
  if ready = some v then pure prior
  else
    let (t,next) ← lower s v
    guard (next.isNone || ready.isNone)
    return (t,next.orElse fun _ => ready)

def fulfill (p : Plan) (s : State) (v : Vertex) : Option State := do
  let c := s.cell v
  guard (c.status = .waiting)
  guard (c.order.isSome && c.failure.isNone)
  let t := s.put v {c with status := .done,order := none}
  let t ← notifyRoot v returned {t with completed := s.completed ++ [v]}
  let (t,ready) ← c.parents.foldlM gather (t,none)
  match ready with
  | none => pure t
  | some next =>
    guard ((p.get next).action != .empty)
    launch next t

def body (p : Plan) (s : State) (v : Vertex) (id reason : Nat) : Option State := do
  let reply ← match (p.get v).action with
    | .wait => some returned
    | .failAfterWait => some (rejected reason)
    | .empty => none
  return {s with tasks := ← s.tasks.settle id reply}

def step (p : Plan) (reason : Nat) (s : State) : Option State := do
  let (job,out) :: tail := s.tasks.queue | none
  let t := {s with tasks := {s.tasks with queue := tail}}
  match job,out with
  | .resume v id,.fulfilled (.scalar (.number n)) =>
    guard n.isZero
    body p t v id reason
  | .complete v,.fulfilled (.scalar .undef) => fulfill p t v
  | .complete v,.rejected (.object error) => reject error 6 t v
  | .publish id,.rejected x =>
    pure {t with tasks := ← t.tasks.settle id (.rejected x)}
  | _,_ => none

def consume (v : Vertex) (s : State) : Option (State × Async.Value) := do
  let [(.caught target,out)] := s.tasks.queue | none
  guard (target = v)
  let value := match out with
    | .fulfilled _ => Async.Value.scalar .null
    | .rejected x => x
  return ({s with tasks := {s.tasks with queue := []}},value)

theorem catch_rejection {s v x} (job : (State.tasks s).queue = [(.caught v,.rejected x)]) :
    consume v s = some ({s with tasks := {s.tasks with queue := []}},x) := by
  rw [consume,job]
  exact bind_some_iff.mpr ⟨(),by unfold guard;rw [ite_eq_left rfl];rfl,rfl⟩

end JsProof.Test262.DynamicCycle
