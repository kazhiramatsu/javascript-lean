
import Test262AsyncGenData

/-!
For-await-of over pristine arrays. Every pull, including the final done
result, takes one AsyncFromSyncIteratorContinuation job followed by a
separate await resumption. Abrupt binding or body completion calls return
on the adapter, awaits its result, and retains the completion. A pristine
array iterator has no return method. Neither array elements nor their
properties can be callable thenables in this closed grammar.

An optional native async generator delegates with yield* to that array.
One additional job resumes the delegation after the adapter promise.
The outer function can instead be an async generator with no yields.
Creation does not enter the body. The first next request starts it and
every later next request is completed in FIFO order.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Values
open Async (Outcome)

inductive Phase where
  | suspendedStart | executing | closing | draining | completed
  deriving Repr, DecidableEq

inductive Stream where
  | direct | suspendedStart | executing | suspendedYield | returning | awaitingClose | completed
  deriving Repr, DecidableEq

structure IteratorResult where
  value : Async.Value
  done : Bool
  deriving Repr, DecidableEq

inductive Tag where
  | unwrap (adapter : Nat) (v : Async.Value) (result : Nat) (done : Bool)
  | resume (result : Nat) (item : Option Item)
  | delegate (result : Nat) (item : Option Item) (dest : Nat)
  | receive (item : Option Item)
  | returnValue (dest : Nat)
  | adapterClosed (result dest : Nat)
  | delegateClosed (reason : Option Fault)
  | closed (result : Nat) (reason : Option Fault)
  | inspect (dest : Nat)
  | done (dest : Nat)
  deriving Repr

inductive Event where
  | create
  | request (id : Nat)
  | beginCall
  | delegateStart
  | delegateNext
  | publish (done : Bool)
  | returnValue
  | adapterClosed
  | pull (done : Bool)
  | unwrap
  | resume
  | close (reason : Option Fault)
  | closed
  | reply (id : Nat) (error : Option Fault)
  | inspect
  | notify
  deriving Repr, DecidableEq

structure World where
  phase : Phase := .suspendedStart
  stream : Stream := .direct
  requests : List Nat := []
  remaining : List Item := []
  cursor : Option Cursor := none
  count : Nat := 0
  tasks : Async.State Tag := {}
  nextObject : Nat := 0
  results : List (Nat × IteratorResult) := []
  faults : List (Nat × Fault) := []
  host : Async.Runtime := {}
  trace : List Event := []
  marks : String := ""
  deriving Repr

def World.push (s : World) (e : Event) : World := { s with trace := s.trace ++ [e] }

def World.alloc (s : World) : World := { s with tasks := s.tasks.alloc }

def World.settle (s : World) (id : Nat) (r : Outcome) : Option World := do
  let tasks ← s.tasks.settle id r
  return { s with tasks }

def World.subscribe (s : World) (id : Nat) (k : Tag) : Option World := do
  let tasks ← s.tasks.subscribe id k
  return { s with tasks }

def World.check (s : World) (ok : Bool) (kind : String := "S") : World :=
  { s with host := { (s.host.push (.check ok)) with checks := s.host.checks && ok }
           marks := s.marks ++ if ok then kind else "E" }

def World.report (s : World) (v : Async.Value) : World :=
  { s with host := s.host.report v, marks := s.marks ++ if v.truth then "F" else "D" }

def World.iterResult (s : World) (x : Async.Value) (done : Bool) : World :=
  { s with nextObject := s.nextObject+1, results := (s.nextObject,⟨x,done⟩) :: s.results }

def World.result (s : World) (id : Nat) : Option IteratorResult :=
  (s.results.find? (fun p => p.1 == id)).map Prod.snd

def World.reject (s : World) (dest : Nat) (e : Fault) : Option World :=
  let id := s.nextObject
  let t := { s with nextObject := id+1, faults := (id,e) :: s.faults }
  let reason := if e == .testError then Async.Value.testError id else .object id
  t.settle dest (.rejected reason)

def World.fault (s : World) : Async.Value → Option Fault
  | .object id | .testError id => (s.faults.find? (fun p => p.1 == id)).map Prod.snd
  | _ => none

def World.wrap (s : World) : Option Item → Async.Value × World
  | none => (Async.undef,s)
  | some (.scalar d) => (.scalar d,s)
  | some _ => (.object s.nextObject,{ s with nextObject := s.nextObject+1 })

def World.adapterPull (s : World) (via : Option Nat) : Option World := do
  guard (s.phase = .executing)
  let item := s.remaining.head?
  let (v,t) := s.wrap item
  let u := { (t.push (.pull item.isNone)) with remaining := s.remaining.tail }
  let adapter := u.tasks.fresh
  let wrapper := adapter + 1
  let r := u.nextObject
  let a ← u.alloc.alloc.settle wrapper (.fulfilled v)
  -- Reserve a fresh result identity now. Publish it only in the unwrap
  -- job, before settling the adapter promise.
  let b ← { a with nextObject := r+1 }.subscribe wrapper (.unwrap adapter v r item.isNone)
  let k := match via with
    | none => Tag.resume r item
    | some dest => Tag.delegate r item dest
  b.subscribe adapter k

def World.pull (s : World) : Option World := do
  match s.stream with
  | .direct => s.adapterPull none
  | .suspendedStart | .suspendedYield =>
    let dest := s.tasks.fresh
    let t := { (s.alloc.push .delegateNext) with stream := Stream.executing }
    let u ← t.adapterPull (some dest)
    u.subscribe dest (.receive s.remaining.head?)
  | _ => none

-- Yield* has already awaited the inner result. Its direct call to
-- AsyncGeneratorYield does not perform the separate Await of ordinary yield.
def World.publish (s : World) (dest : Nat) (r : IteratorResult) : Option World := do
  guard (s.stream = .executing)
  let stage := if r.done then Stream.completed else .suspendedYield
  let t := { (s.push (.publish r.done)) with stream := stage }
  (t.iterResult r.value r.done).settle dest (.fulfilled (.object t.nextObject))

-- AsyncFromSyncIteratorPrototype.return takes the built-in absent-method
-- branch. Its promise already contains the iterator result, so the close
-- itself adds one await job.
def World.closeArray (s : World) (reason : Option Fault) : Option World := do
  let t := { (s.push (.close reason)) with phase := Phase.closing }
  let dest := t.tasks.fresh
  let result := t.nextObject
  let u ← (t.iterResult Async.undef true).alloc.settle dest (.fulfilled (.object result))
  u.subscribe dest (.closed result reason)

-- AsyncGeneratorUnwrapYieldResumption first awaits the value of return.
-- The delegating yield* then awaits the adapter return. Only the outermost
-- close job restores the completion with which the consumer stopped.
def World.closeDelegate (s : World) (reason : Option Fault) : Option World := do
  let t := { (s.push (.close reason)) with phase := Phase.closing, stream := Stream.returning }
  let dest := t.tasks.fresh
  let u ← t.alloc.alloc.settle (dest+1) Async.unitResult
  let v ← u.subscribe (dest+1) (.returnValue dest)
  v.subscribe dest (.delegateClosed reason)

def World.close (s : World) (reason : Option Fault) : Option World :=
  match s.stream with
  | .direct => s.closeArray reason
  | .suspendedYield => s.closeDelegate reason
  | _ => none

def World.returnValue (s : World) (dest : Nat) : Option World := do
  guard (s.stream = .returning)
  let t := { (s.push .returnValue) with stream := Stream.awaitingClose }
  let id := t.tasks.fresh
  let obj := t.nextObject
  let u ← (t.iterResult Async.undef true).alloc.settle id (.fulfilled (.object obj))
  u.subscribe id (.adapterClosed obj dest)

def World.adapterClosed (s : World) (dest : Nat) : Option World := do
  guard (s.stream = .awaitingClose)
  let t := { (s.push .adapterClosed) with stream := Stream.completed }
  (t.iterResult Async.undef true).settle dest (.fulfilled (.object t.nextObject))

def World.reply (s : World) (form : Form) (dest : Nat)
    (reason : Option Fault) : Option World :=
  let t := s.push (.reply dest reason)
  match reason with
  | some e => t.reject dest e
  | none =>
    match form with
    | .function => t.settle dest Async.unitResult
    | .generator =>
      (t.iterResult Async.undef true).settle dest (.fulfilled (.object t.nextObject))

def World.drainRequests (s : World) : List Nat → Option World
  | [] => some { s with phase := .completed, requests := [] }
  | id :: rest => do
    let t ← { s with requests := rest }.reply .generator id none
    t.drainRequests rest

def World.finish (s : World) (form : Form) (reason : Option Fault) : Option World := do
  let id :: rest := s.requests | none
  guard (form == .generator || rest.isEmpty)
  let t := { s with phase := Phase.draining, requests := rest }
  let u ← t.reply form id reason
  u.drainRequests rest

def fresh (p : Program) : World :=
  { remaining := p.items, cursor := p.yields.map Cursor.suspended,
    stream := if p.delegated then .suspendedStart else .direct,
    trace := (if p.delegated then [.delegateStart] else []) ++
      (if p.form == .generator then [.create] else []) }

-- In the function case the sole request stands for the async capability.
-- In the generator case all entries are explicit next requests.
def request (form : Form) (s : World) : Option World := do
  let id := s.tasks.fresh
  let t := s.alloc.push (if form == .generator then .request id else .beginCall)
  match s.phase with
  | .suspendedStart => ({ t with requests := [id], phase := Phase.executing }).pull
  | .executing | .closing =>
    guard (form = .generator)
    return { t with requests := s.requests ++ [id] }
  | .completed =>
    guard (form = .generator)
    t.reply .generator id none
  | .draining => none

private def assertion (p : Program) (s : Env) : Assertion → Option Bool
  | .same name expected => do
    let (_, .scalar d) ← s.bindings.find? (fun pair => pair.1 == name) | none
    return Harness.same d expected
  | .free name =>
    some (!p.outer.contains name && !s.bindings.any (fun pair => pair.1 == name))

private def checks (p : Program) (env : Env) (s : World) : List Assertion → Option World
  | [] => { s with count := s.count+1 }.pull
  | a :: rest => do
    let ok ← assertion p env a
    let t := s.check ok (match a with | .same .. => "S" | .free _ => "R")
    if ok then checks p env t rest else t.close (some .testError)

def consume (p : Program) (s : World) : Option Item → Option World
  | none => s.finish p.form none
  | some x => do
    match ← destructure 64 p.pattern x { cursor := s.cursor } with
    | .abrupt e env => ({ s with cursor := env.cursor }).close (some e)
    | .bound env =>
      let t := { s with cursor := env.cursor }
      match p.body with
      | .ret => t.close none
      | .count tests => checks p env t tests

private def observeCheck (s : World) (id : Nat) (ok : Bool) : Option World :=
  let t := s.check ok
  if ok then t.settle id Async.unitResult else t.reject id .testError

def observe (s : World) (id : Nat) : Observer → Outcome → Option World
  | .count n, .fulfilled _ => observeCheck s id (s.count == n)
  | .count _, .rejected reason => (s.report reason).settle id Async.unitResult
  | .rejects _, .fulfilled _ => s.reject id .testError
  | .rejects expected, .rejected reason => do
    let actual ← s.fault reason
    observeCheck s id (expected == actual)
  | .rejectsAfter _ _ message, .fulfilled _ =>
    (s.report (.scalar (.text message))).settle id Async.unitResult
  | .rejectsAfter n expected _, .rejected reason => do
    if s.count != n then return ← (s.check false).reject id .testError
    let actual ← s.fault reason
    observeCheck (s.check true) id (expected == actual)
  | .closed expected, .fulfilled _ => do
    let cursor ← s.cursor
    let (done,after) := cursor.next
    observeCheck { s with cursor := some after } id (expected == done)
  | .closed _, .rejected reason => s.settle id (.rejected reason)

def handle (p : Program) (s : World) : Async.Job Tag → Option World
  | (.unwrap adapter v result done, .fulfilled x) => do
    guard (v = x)
    let t := s.push .unwrap
    let r := IteratorResult.mk v done
    ({ t with results := (result,r) :: t.results }).settle adapter
      (.fulfilled (.object result))
  | (.resume result item,.fulfilled (.object obj)) => do
    guard (obj = result ∧ s.phase = .executing)
    let r ← s.result result
    guard (r.done = item.isNone)
    consume p (s.push .resume) item
  | (.delegate result item dest,.fulfilled (.object obj)) => do
    guard (obj = result ∧ s.phase = .executing)
    let r ← s.result result
    guard (r.done = item.isNone)
    s.publish dest r
  | (.receive item,.fulfilled (.object obj)) => do
    guard (s.phase = .executing)
    let r ← s.result obj
    guard (r.done = item.isNone)
    guard (s.stream = if r.done then .completed else .suspendedYield)
    consume p (s.push .resume) item
  | (.returnValue dest,.fulfilled (.scalar .undef)) => s.returnValue dest
  | (.adapterClosed result dest,.fulfilled (.object obj)) => do
    guard (obj = result ∧ s.phase = .closing)
    guard (s.result result = some ⟨Async.undef,true⟩)
    s.adapterClosed dest
  | (.delegateClosed reason,.fulfilled (.object obj)) => do
    guard (s.stream = .completed ∧ s.phase = .closing)
    guard (s.result obj = some ⟨Async.undef,true⟩)
    (s.push .closed).finish p.form reason
  | (.closed result reason,.fulfilled (.object obj)) => do
    guard (obj = result ∧ s.phase = .closing)
    guard (s.result result = some ⟨Async.undef,true⟩)
    (s.push .closed).finish p.form reason
  | (.inspect id,r) => observe (s.push .inspect) id p.observer r
  | (.done id,.fulfilled v) | (.done id,.rejected v) =>
    ((s.push .notify).report v).settle id Async.unitResult
  | _ => none

def launch (p : Program) : Option World := do
  let s ← request p.form (fresh p)
  let dest := s.tasks.fresh
  let t ← s.alloc.subscribe 0 (.inspect dest)
  t.alloc.subscribe dest (.done (dest+1))

def step (p : Program) (s : World) : Option World := do
  let job ← s.tasks.queue.head?
  handle p { s with tasks := { s.tasks with queue := s.tasks.queue.tail } } job

def drain (p : Program) (s : World) : Nat → Option World
  | 0 => if s.tasks.queue.isEmpty then some s else none
  | n+1 => do
    if s.tasks.queue.isEmpty then return s
    drain p (← step p s) n

def Program.run (p : Program) (fuel : Nat) : Option World := do
  drain p (← launch p) fuel

def World.observed (s : World) : Async.Runtime :=
  { s.host with promises := { unhandled := s.tasks.unhandled } }

def Stream.stopped : Stream → Bool
  | .direct | .completed => true
  | _ => false

def World.verdict (s : World) : Async.Verdict :=
  if s.stream.stopped && s.phase == .completed && s.tasks.queue.isEmpty && s.requests.isEmpty then
    Async.verdict .normal s.observed
  else .active

def Program.check (p : Program) : Bool :=
  (p.run 128).any (fun s => decide (s.verdict = .complete))

end JsProof.Test262.AsyncGen
