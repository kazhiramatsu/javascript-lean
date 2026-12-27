import Test262AsyncGeneratorRequestsLaunch

/-!
The job handler reads fields only from a recorded iterator result after checking its actual promise delivery. Each assertion list stops on failure. The third nested next runs before returning undefined from its parent's callback. All Promise.all inputs fulfill with undefined or reject with an assertion failure. The array is opaque because the success handler ignores its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def nextId : Nat → Ops → Nat
  | fresh,[] => fresh
  | fresh,.alloc :: rest => nextId (fresh+1) rest
  | fresh,_ :: rest => nextId fresh rest

def nextWatch (fresh : Nat) (s : Actor) : Role → Batch
  | .early last =>
    let next := s.stream.submit fresh
    let dest := nextId fresh next.2
    let registered := watch dest ⟨2,fresh,last,.simple⟩ ++ finish 2 dest (dest+1) .report
    (⟨next.1,s.log⟩,next.2 ++ registered)
  | _ => (s,[])

def mismatch (s : Actor) (child : Nat) : Batch :=
  (s,[.settle child (.rejected (.testError child))])

def callback (fresh : Nat) (s : Actor) (child : Nat) (client : Expect)
    (v : Async.Value) (done : Bool) : Batch :=
  let first := client.role.tests s.stream.marked
  let inspected := (s.log.read client.request v done).append first
  if passed first then
    let order := inspected.order+1
    let tests := client.watch.tests order v done
    let ready := Actor.mk s.stream {(inspected.append tests) with order}
    if passed tests then
      let next := nextWatch fresh ready client.role
      (next.1,next.2 ++ [.settle child Async.unitResult])
    else mismatch ready child
  else mismatch ⟨s.stream,inspected⟩ child

def selected (s : Actor) (cap : Nat) (sel : SelectionJob) (rest : List SelectionJob)
    (v : Async.Value) (done : Bool) : Batch :=
  let tests := sel.tests v s.stream.counter
  let checked := Actor.mk s.stream ((s.log.read sel.request v done).append tests)
  if passed tests then (checked,awaitValues cap rest) else mismatch checked cap

def gather (s : Actor) (slot child cap : Nat) (r : Async.Outcome) : Batch :=
  let waiting := s.log.waiting.erase slot
  let settled : Ops := match r with
    | .fulfilled _ => if waiting.isEmpty then [.settle cap (.fulfilled (.object 1))] else []
    | .rejected e => [.settle cap (.rejected e)]
  (⟨s.stream,{s.log with waiting}⟩,settled ++ [.settle child Async.unitResult])

def report (s : Actor) (child : Nat) (method : Terminal) (r : Async.Outcome) : Batch :=
  let output := match r,method with
    | .fulfilled v,.catchOnly => (s.log,Async.Outcome.fulfilled v)
    | .fulfilled v,.report => (s.log.record v,Async.unitResult)
    | .fulfilled _,.success => (s.log.record Async.undef,Async.unitResult)
    | .rejected e,_ => (s.log.record e,Async.unitResult)
  (⟨s.stream,output.1⟩,[.settle child output.2])

def inspect (s : Actor) (request : Nat) (r : Async.Outcome) :
    Option (Async.Value × Bool) := do
  let some (.item v done) := s.stream.buffer.find request | none
  guard (r = (AsyncGeneratorQueue.Response.item v done).result request)
  return (v,done)

def dispatch (fresh : Nat) (s : Actor) : Job → Option Batch
  | (.resume _ request,result) => do
    let (state,ops) ← s.stream.resume fresh request result
    return (⟨state,s.log⟩,ops)
  | (.callback child client,result) => do
    let (v,done) ← inspect s client.request result
    return callback fresh s child client v done
  | (.awaitValue cap sel rest,result) => do
    let (v,done) ← inspect s sel.request result
    return selected s cap sel rest v done
  | (.collect slot child cap,result) => do
    guard (s.log.waiting.contains slot)
    return gather s slot child cap result
  | (.finish _ child method,result) => some (report s child method result)

end JsProof.Test262.AsyncGeneratorRequests
