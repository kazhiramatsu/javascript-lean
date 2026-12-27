import Test262PromiseMethodResolution

/-!
ECMA-262 (2025) §§27.2.2.1, 27.2.5.1–4. Each then-handler receives one
argument. A callable finally-handler receives none. A normal cleanup calls
PromiseResolve, subscribes the thunk or thrower to that promise and returns
the resulting promise to the original reaction. Its adoption uses exactly
the same asynchronous path as a user callback returning a native promise.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (Outcome)

def value : Outcome → Async.Value
  | .fulfilled v | .rejected v => v

def failed (s : World) : Outcome × World :=
  (.rejected (.testError s.nextObject),{ s.check false with nextObject := s.nextObject+1 })

def body (f : Frame) (s : World) : List Command → Option (Outcome × World)
  | [] => some (Async.unitResult,s)
  | .exit reject x :: _ => do
    let (v,t) ← s.eval f x
    return (Async.outcome reject v,t)
  | .report x :: rest => do
    let (v,t) ← s.eval f x
    body f (t.report v) rest
  | .assert check :: rest => do
    let (ok,t) ← s.test f check
    if ok then body f (t.check true) rest else some (failed t)
  | .unless check message :: rest => do
    let (ok,t) ← s.test f check
    if ok then body f t rest else some (Async.unitResult,t.report (.scalar (.text message)))
  | .push x :: rest => do body f (← s.append f x) rest

def callback (s : World) (f : Frame) : Handler → Option (Outcome × World)
  | .absent => none
  | .done => some (Async.unitResult,(s.log (.argumentCount f.arity)).report f.arg)
  | .callback code => body f (s.log (.argumentCount f.arity)) code

def respond (s : World) (dest : Pair) (r : Outcome) : Handler → Option World
  | .absent => s.attempt dest r
  | h => do
    let (out,t) ← callback s ⟨1,value r⟩ h
    t.attempt dest out

-- Own then wrappers are restricted to a single push followed by exact
-- forwarding through Promise.prototype.then.apply(this, arguments).
def beforeThen (s : World) (id : Nat) : Option World :=
  match s.getThen (.promise id) with
  | .callable .builtin => some s
  | .callable (.wrapper x) => s.append {} x
  | _ => none

def cleaned (s : World) (dest : Pair) (original : Outcome) : Outcome → Option World
  | .rejected e => s.attempt dest (.rejected e)
  | .fulfilled replacement => do
    let (id,t) ← immediate s false replacement
    let w ← beforeThen t id
    let u ← w.allocate.listen id w.fresh.dest (.restore w.fresh original)
    u.attempt dest (.fulfilled (.promise w.fresh.dest))

def cleanup (s : World) (dest : Pair) (r : Outcome) : Handler → Option World
  | .absent => s.attempt dest r
  | h => do
    let (out,t) ← callback s {} h
    cleaned t dest r out

def restore (s : World) (dest : Pair) (original : Outcome) : Outcome → Option World
  | .fulfilled _ => s.attempt dest original
  | .rejected e => s.attempt dest (.rejected e)

def reaction (s : World) (cap : Pair) (r : Outcome) : Link → Option World
  | .thenPair ok err =>
    respond (s.log (.handler cap.dest r)) cap r (if r.isRejection then err else ok)
  | .cleanup h => cleanup (s.log (.handler cap.dest r)) cap r h

def handle (s : World) : Job → Option World
  | (.reaction cap link,r) => reaction s cap r link
  | (.restore cap original,r) => restore s cap original r
  | (.forward target ignored,r) => forward s target ignored r
  | (.assimilate dest receiver method,.fulfilled (.scalar .undef)) =>
    assimilate s dest receiver method
  | _ => none

def pop (s : World) : World := { s with tasks := { s.tasks with queue := s.tasks.queue.tail } }

def engine : Reactions.Engine World Job := ⟨fun s => s.tasks.queue,pop,handle⟩

def connect (s : World) (id : Nat) (link : Link) : Option World := do
  let t ← beforeThen s id
  t.allocate.listen id t.fresh.dest (.reaction t.fresh link)

def chain (s : World) (id : Nat) : List Link → Option (Nat × World)
  | [] => some (id,s)
  | link :: rest => do chain (← connect s id link) s.fresh.dest rest

def install (s : World) (x : Async.Value) (m : Then) : World :=
  { s with methods := (x,m) :: s.methods }

def allowed : Async.Value → Bool
  | .promise _ | .object _ => true
  | _ => false

def execute (s : World) : Statement → Option World
  | .reserve name => do
    guard (lookup name s.globals).isNone
    return s.bind name (.value Async.undef)
  | .init name x => do
    let (v,t) ← s.eval {} x
    t.put name (.value v)
  | .array => do
    guard (!s.array)
    return { s with array := true }
  | .push x => s.append {} x
  | .test op => s.verify op
  | .accessor name x => do
    let v ← s.read name
    guard (allowed v)
    if let .accessor _ := s.getThen v then none
    return install s v (.accessor x)
  | .thenable name code => do
    let (v,t) ← s.eval {} .newObject
    (install t v (.callable (.custom code))).put name (.value v)
  | .wrapper name x => do
    let .promise id ← s.read name | none
    guard (s.original id)
    return install s (.promise id) (.callable (.wrapper x))
  | .poison name x => do
    let (v,t) ← s.eval {} .newObject
    (install t v (.accessor x)).put name (.value v)
  | .overrideThen name code => do
    let v ← s.read name
    guard (allowed v)
    if let .accessor _ := s.getThen v then none
    return install s v (.callable (.custom code))
  | .chain head links save => do
    let (id,t) ← start s head
    let (result,u) ← chain t id links
    match save with
    | none => return u
    | some name => u.put name (.value (.promise result))
  | .invoke name x => do
    let .resolver cap reject ← lookup name s.globals | none
    s.invoke cap reject x

def scriptRun (s : World) : List Statement → Option World
  | [] => some s
  | op :: more => do scriptRun (← execute s op) more

def Program.launch (p : Program) (helpers : Bool) : Option World :=
  scriptRun { helpers } p.statements

def Program.run (p : Program) (helpers : Bool) (budget : Nat) : Option World := do
  engine.run (← p.launch helpers) budget

def World.observed (s : World) : Async.Runtime :=
  { s.host with promises := { unhandled := s.tasks.unhandled } }

def World.verdict (s : World) : Async.Verdict :=
  if s.tasks.queue.isEmpty then Async.verdict .normal s.observed else .active

def Program.check (p : Program) (helpers : Bool) : Bool :=
  (p.run helpers 64).any (fun s => decide (s.verdict = .complete))

end JsProof.Test262.PromiseMethod
