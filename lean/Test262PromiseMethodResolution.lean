import Test262PromiseMethodSyntax

/-!
ECMA-262 (2025) §§27.2.1.3 and 27.2.2.2. Reading then, claiming the
shared resolver pair and rejecting a self-resolution all happen before
returning to the caller. The enqueued job retains the selected method and
receiver and creates a new resolver pair when it runs.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (Outcome)

def World.issue (s : World) : World := { s with nextPair := s.nextPair+1 }

def World.pair (s : World) (id : Nat) : Pair := ⟨id,s.nextPair⟩

def World.fresh (s : World) : Pair := s.pair s.tasks.fresh

def World.allocate (s : World) : World := { s.issue with tasks := s.tasks.alloc }

def World.claim (s : World) (cap : Pair) (r : Outcome) : World :=
  { s.log (.claim cap r) with claimed := cap.token :: s.claimed }

def World.settle (s : World) (id : Nat) (r : Outcome) : Option World := do
  let some (.pending _) := s.tasks.lookup id | none
  let tasks ← s.tasks.settle id r
  return { s.log (.settle id r) with tasks }

def World.listen (s : World) (source dest : Nat) (tag : Tag) : Option World := do
  let tasks ← s.tasks.subscribe source tag
  return { s.log (.install source dest) with tasks }

def deferredJob (id : Nat) (v : Async.Value) (method : Method) : Job :=
  (.assimilate id v method,Async.unitResult)

def World.defer (s : World) (id : Nat) (v : Async.Value) (method : Method) : World :=
  { s.log (.deferred id v) with tasks :=
    { s.tasks with queue := s.tasks.queue ++ [deferredJob id v method] } }

def World.newTypeError (s : World) (dest : Nat) : World :=
  { s.log (.self dest s.nextObject) with
    nextObject := s.nextObject+1, typeErrors := s.nextObject :: s.typeErrors }

def World.readThen (s : World) (id : Nat) (v : Async.Value) : Option World :=
  let t := s.log (.get v)
  match s.getThen v with
  | .none => t.settle id (.fulfilled v)
  | .accessor x => do
    let (reason,u) ← t.eval {} x
    u.settle id (.rejected reason)
  | .callable method => some (t.defer id v method)

def World.finish (s : World) (id : Nat) : Outcome → Option World
  | .rejected reason => s.settle id (.rejected reason)
  | .fulfilled v =>
    if v = .promise id then (s.newTypeError id).settle id (.rejected (.object s.nextObject))
    else match v with
      | .scalar _ => s.settle id (.fulfilled v)
      | _ => s.readThen id v

def World.attempt (s : World) (cap : Pair) (r : Outcome) : Option World :=
  if s.claimed.contains cap.token then some s else (s.claim cap r).finish cap.dest r

-- The only direct invocations of resolver parameters or saved resolver
-- variables. Evaluation of the argument precedes even an ignored call.
def World.invoke (s : World) (cap : Pair) (reject : Bool) (x : Expr) : Option World := do
  let (v,t) ← s.eval {} x
  t.attempt cap (Async.outcome reject v)

def World.verify (s : World) (op : Test) : Option World := do
  let (ok,t) ← s.test {} op
  guard ok
  return t.check true

def World.verifyReceiver (s : World) (receiver : Option Async.Value) (x : Expr) :
    Option World := do
  let some v := receiver | none
  let (actual,t) ← s.eval {} x
  guard (actual.same v)
  return t.check true

def calls (cap : Pair) (receiver : Option Async.Value) (s : World) : List Call → Option World
  | [] => some s
  | .raise x :: _ => s.invoke cap true x
  | .test op :: rest => do calls cap receiver (← s.verify op) rest
  | .receiver x :: rest => do calls cap receiver (← s.verifyReceiver receiver x) rest
  | .save name reject :: rest => do
    calls cap receiver (← s.put name (.resolver cap reject)) rest
  | .push x :: rest => do calls cap receiver (← s.append {} x) rest
  | .invoke reject x :: rest => do calls cap receiver (← s.invoke cap reject x) rest

-- Promise.resolve on an intact same-constructor promise reuses it even
-- when the promise has a custom own then method.
def immediate (s : World) (reject : Bool) (value : Async.Value) : Option (Nat × World) := do
  if !reject then
    if let .promise id := value then return (id,s)
  let t ← s.allocate.attempt s.fresh (Async.outcome reject value)
  return (s.fresh.dest,t)

def start (s : World) : Head → Option (Nat × World)
  | .existing name => do
    let .promise id ← s.read name | none
    return (id,s)
  | .immediate reject x => do
    let (v,t) ← s.eval {} x
    immediate t reject v
  | .construct body => do
    return (s.fresh.dest,← calls s.fresh none s.allocate body)

-- The native then call also constructs its own result capability, which
-- fulfills with the undefined returned by the resolver function.
def native (s : World) (target : Pair) (v : Async.Value) : Option World := do
  let .promise id := v | none
  s.allocate.listen id s.fresh.dest (.forward target s.fresh)

def assimilate (s : World) (dest : Nat) (v : Async.Value) (m : Method) : Option World :=
  let t := (s.log (.dispatch dest v)).issue
  match m with
  | .custom body => calls (s.pair dest) (some v) t body
  | .builtin => native t (s.pair dest) v
  | .wrapper x => do native (← t.append {} x) (s.pair dest) v

def forward (s : World) (target ignored : Pair) (r : Outcome) : Option World := do
  let t ← s.attempt target r
  t.attempt ignored Async.unitResult

end JsProof.Test262.PromiseMethod
