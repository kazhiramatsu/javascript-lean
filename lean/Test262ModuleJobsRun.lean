import Test262ModuleJobsRead

/-!
A competing chain and the module share one FIFO. A fulfilled await
resumes the body, whereas reaching its end settles the capability and
drains the remaining jobs. The replacement loop observes its slot anew
on every iteration. An exhausted bound cannot satisfy the host.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs
open Values

open ModuleAsync (World normal initial started attach push pushResult wait
  replacePromise checked report finish accepted)

def callbacks : List Text → Nat → World → Option (Nat × World)
  | [],id,s => some (id,s)
  | x :: rest,id,s => do
    let (next,t) ← attach s id (fun child => .push child (.text x))
    callbacks rest next t

def launch (p : Race) : Option World := do
  let (head,s) ← started (initial {}) (.fulfilled (.scalar p.initial))
  let (parent,t) ← callbacks p.ticks head s
  let (observer,u) ← attach t parent (fun id => .compare id (p.expected.map Datum.text))
  let (_,v) ← attach u observer .notify
  return v

def pause (s : World) (arg : ModuleAsync.V) : Option World := do
  let (.fulfilled _,t) ← wait s arg | none
  return t

def perform (s : World) : Operation → Option World
  | .suspend d => pause s (.scalar d)
  | .push x => some (push s (.text x))
  | .waitLength x =>
    let (length,t) := pushResult s (.text x)
    pause t length

def body : List Operation → World → Option World
  | [],s => some s
  | op :: rest,s => do body rest (← perform s op)

def seed (p : Replacement) : Option World :=
  replacePromise (initial {vars := [p.slot]}) p.slot p.steps

abbrev Sample := Nat × Bool

def test (slot : String) (s : World) : Option (Sample × World) := do
  let .promise id ← ModuleAwait.lookup slot s.env | none
  let (.fulfilled (.scalar (.flag result)),t) ← wait s (.promise id) | none
  return ((id,result),t)

-- Each iteration re-evaluates the reference. No old promise is carried
-- into the next condition. A true final value makes this loop diverge.
def repeatWhile (slot : String) : Nat → World → Option (List Sample × World)
  | 0,_ => none
  | n+1,s => do
    let ((id,value),t) ← test slot s
    if value then
      let (rest,u) ← repeatWhile slot n t
      return ((id,true) :: rest,u)
    else return ([(id,false)],t)

def entry : List Datum → Nat → Option Datum
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => entry xs n

def matchesLog (log : List Datum) : Observation → Bool
  | .length n => log.length == n
  | .element i value => decide (entry log i = some (.number (.ofNat value)))

-- A failed synchronous assertion exits the module before $DONE.
def observe : List Observation → World → Option World
  | [],s => some (report s false)
  | x :: xs,s => do
    guard (matchesLog s.log x)
    observe xs (checked s true)

def before : Program → Option World
  | .race p => do body p.body (← launch p)
  | .loop p => do
    let (_,t) ← repeatWhile p.slot 128 (← seed p)
    observe p.comparisons t

def result (p : Program) := before p >>= finish

def observed : Program → World → Bool
  | .race p,t => decide (t.compared = [p.expected.map Datum.text]) && decide (t.assertions = 1)
  | .loop p,t => decide (t.assertions = p.comparisons.length)

def check (helper : Bool) (p : Program) : Bool :=
  p.helper == helper && match result p with
    | some t => accepted t && observed p t
    | none => false

-- Controls distinguish execution failures from unsupported syntax.
-- A negative comparison inside a promise sends a real reason to $DONE.
def probe (helper : Bool) (raw : String) : Option Bool := do
  let .ok ts := lexAll raw | none
  let some p := parse ts | none
  guard (p.helper == helper)
  if check helper p then return true
  match p with
  | .race _ =>
    let t ← result p
    guard (t.reports == [true] && t.failures == 1 && t.assertions == 1 &&
      t.delivered == [normal] && t.engine.queue.isEmpty && t.engine.unhandled.isEmpty)
    return false
  | .loop loop =>
    let (_,t) ← repeatWhile loop.slot 128 (← seed loop)
    guard (loop.comparisons.any fun o => !matchesLog t.log o)
    return false

end JsProof.Test262.ModuleJobs
