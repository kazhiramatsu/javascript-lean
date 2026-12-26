
import Test262AsyncSyntax

/-!
ECMA-262 (2025), §§14.15, 27.2.2.1, 27.2.5.4.1, 27.7.5.
Each call runs up to its first await before control returns to the caller.
An await never consumes the awaited result inline. A normal finally preserves
the prior completion, even across an await. An abrupt finally overrides it.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async

inductive Stop where
  | finish (result : Outcome)
  | suspend (mode : Mode) (input : Start) (rest : List Instruction)
  deriving Repr

def segment (arg : Value) (fallback : Outcome) (s : Runtime) :
    List Instruction → Option (Stop × Runtime)
  | [] => some (.finish fallback,s)
  | .effect op :: rest => do
    let (thrown,t) ← s.effect arg op
    match thrown with
    | some e => return (.finish (.rejected e),t)
    | none => segment arg fallback t rest
  | .exit reject x :: _ => do
    let (v,t) ← s.eval arg x
    return (.finish (outcome reject v),t)
  | .pause mode input :: rest => some (.suspend mode input rest,s)

def suspend (f : Frame) (s : Runtime) (mode : Mode) (input : Start)
    (rest : List Instruction) : Option Runtime := do
  let (id,t) ← start s f.arg input
  (t.push (.pause f.dest id)).subscribe id (.resume f mode rest)

def finish (f : Frame) (s : Runtime) : Stop → Option Runtime
  | .finish r => s.settle f.dest r
  | .suspend mode input rest => suspend f s mode input rest

def complete (f : Frame) (s : Runtime) : Stop → Option Runtime
  | .finish r => do
    match f.cleanup with
    | none => s.settle f.dest r
    | some code =>
      let (stop,t) ← segment f.arg r s code
      finish { f with cleanup := none, fallback := r } t stop
  | .suspend mode input rest => suspend f s mode input rest

def execute (f : Frame) (s : Runtime) (code : List Instruction) : Option Runtime := do
  let (stop,t) ← segment f.arg f.fallback s code
  complete f t stop

def enter (id : Nat) (arg : Value) (s : Runtime) (body : Body) : Option Runtime :=
  execute ⟨id,arg,unitResult,body.cleanup⟩ s body.code

def resume (f : Frame) (s : Runtime) (mode : Mode) (rest : List Instruction) :
    Outcome → Option Runtime
  | .rejected e => complete f s (.finish (.rejected e))
  | .fulfilled v =>
    match mode with
    | .discard => execute f s rest
    | .ret => complete f s (.finish (.fulfilled v))
    | .raise => complete f s (.finish (.rejected v))

-- Missing rejection handlers propagate the original abrupt completion.
-- Calling $DONE as a handler forwards the original argument to the host.
def handle (id : Nat) (s : Runtime) (r : Outcome) (arg : Value) : Handler → Option Runtime
  | .absent => s.settle id r
  | .done => (s.report arg).settle id unitResult
  | .callback body => enter id arg s body

def runJob (s : Runtime) : Job Reaction → Option Runtime
  | (.link id pair,r) =>
    let t := s.push (.link id r)
    match r with
    | .fulfilled x => handle id t r x pair.success
    | .rejected e => handle id t r e pair.failure
  | (.resume f mode rest,r) => resume f (s.push (.resume f.dest r)) mode rest r

def Runtime.dropHead (s : Runtime) : Runtime :=
  { s with promises := { s.promises with queue := s.promises.queue.tail } }

def step (s : Runtime) : Option Runtime := do
  let job ← s.promises.queue.head?
  runJob s.dropHead job

def drain (s : Runtime) : Nat → Option Runtime
  | 0 => if s.promises.queue.isEmpty then some s else none
  | n+1 => do
    if s.promises.queue.isEmpty then return s
    drain (← step s) n

def invoke (s : Runtime) : Head → Option (Nat × Runtime)
  | .start input => start s undef input
  | .asyncCall body => do
    let id := s.promises.fresh
    return (id,← enter id undef (s.alloc.push (.start id)) body)

def chain (s : Runtime) (id : Nat) : List Pair → Option (Nat × Runtime)
  | [] => some (id,s)
  | pair :: rest => do
    let dest := s.promises.fresh
    let t ← s.alloc.subscribe id (.link dest pair)
    chain t dest rest

-- The script completion and the host's async notification are independent.
inductive Main where
  | normal
  | abrupt (reason : Value)
  deriving Repr, DecidableEq

def scriptRun (s : Runtime) : List Statement → Option (Main × Runtime)
  | [] => some (.normal,s)
  | .init name x :: rest => do
    let (v,t) ← s.eval undef x
    scriptRun (t.bindVar name v) rest
  | .effect op :: rest => do
    let (thrown,t) ← s.effect undef op
    match thrown with
    | none => scriptRun t rest
    | some e => return (.abrupt e,t)
  | .raise x :: _ => do
    let (e,t) ← s.eval undef x
    return (.abrupt e,t)
  | .chain head links save :: rest => do
    let (id,t) ← invoke s head
    let (out,u) ← chain t id links
    let w := match save with
      | none => u
      | some name => u.bindVar name (.promise out)
    scriptRun w rest

def Program.run (p : Program) (budget : Nat) : Option (Main × Runtime) := do
  let (result,s) ← scriptRun {} p.statements
  return (result,← drain s budget)

end JsProof.Test262.Async
