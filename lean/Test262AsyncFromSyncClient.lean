import Test262AsyncFromSyncObserve

/-!
Sequential .then/.catch clients. The first request of a nested client
registers the second only after fulfillment. The final request occurs
inside its handler, before either handler's result capability is resolved.
No callback returns the inner promise. This ordering is checked explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
inductive Kind where
  | openNested (q : Request) (test : Expect)
  | compare (test : Expect) (again : Bool)
  | rescue
  | notify
  deriving Repr, DecidableEq

structure ClientLog where
  checks : List Observation := []
  reports : List Async.Value := []
  reactions : List Kind := []
  deriving Repr

abbrev World := Machine Kind ClientLog

def next : Request := ⟨.next,none⟩

def unit : Async.Outcome := .fulfilled (.scalar .undef)

def chain (s : World) (id : Nat) (k last : Kind) : Option World := do
  let (middle,t) ← s.link id k
  let (_,u) ← t.link middle last
  pure u

def notice (s : World) (dst : Nat) (v : Async.Value) : Option World :=
  let log := {s.extra with reports := s.extra.reports ++ [v]}
  Machine.settle {s with extra := log} dst unit

def record (s : World) (obs : Observation) : World :=
  {s with extra := {s.extra with checks := s.extra.checks ++ [obs]}}

def runChecks (g : Generator) (dst : Nat) (again : Bool) (s : World) :
    List Observation → Option World
  | [] => do
    if again then
      let (id,t) ← s.request g next
      let u ← chain t id (.compare (.completed .undef) false) .notify
      u.settle dst unit
    else s.settle dst unit
  | o :: rest =>
    let t := record s o
    if o.ok then runChecks g dst again t rest else t.settle dst (.rejected (.testError 2))

def handle (g : Generator) : Client Kind ClientLog := fun initial src dst k out => do
  let log := {initial.extra with reactions := initial.extra.reactions ++ [k]}
  let s := {initial with extra := log}
  match k with
  | .notify =>
    match out with
    | .fulfilled v | .rejected v => notice s dst v
  | .rescue =>
    match out with
    | .fulfilled _ => s.settle dst out
    | .rejected v => notice s dst v
  | .openNested q test =>
    match out with
    | .fulfilled _ =>
      let (id,t) ← s.request g q
      let u ← chain t id (.compare test true) .rescue
      u.settle dst unit
    | .rejected _ => s.settle dst out
  | .compare test again =>
    let r ← s.answer src out
    match test.observe r with
    | .ok comparisons => runChecks g dst again s comparisons
    | .error v => s.settle dst (.rejected v)

/-- In the synchronous script the instanceof check happens as soon as the
    request promise is returned. Its queue is drained only afterwards. -/
def Program.start (p : Program) : Option World := do
  let (id,s) ← (Machine.request ({extra := {}} : World) p.generator next)
  match p.use with
  | .promise =>
    let native := (s.tasks.lookup id).isSome
    pure (record s (.native native))
  | .single e => chain s id (.compare e false) .notify
  | .nested q e => chain s id (.openNested q e) .rescue

def Program.machine (p : Program) := engine (handle p.generator)

def Program.reactions (p : Program) : List Kind :=
  match p.use with
  | .promise => []
  | .single e => [.compare e false,.notify]
  | .nested q e =>
    [.openNested q e,.rescue,.compare e true,.compare (.completed .undef) false,.rescue,.notify]

def Program.requests (p : Program) : List Request :=
  match p.use with
  | .nested q _ => [next,q,next]
  | _ => [next]

def plan (g : Generator) (phase : Phase) : List Request → List Step
  | [] => []
  | r :: rest =>
    let step := advance g phase r
    step :: plan g step.result.phase rest

def Program.steps (p : Program) := plan p.generator .suspendedStart p.requests

def Trace.request : Trace → Option Request
  | .submit _ q => some q
  | _ => none

def Trace.event : Trace → Option Event
  | .operation e => some e
  | _ => none

def World.requests (s : World) : List Request := s.log.filterMap Trace.request

def World.events (s : World) : List Event := s.log.filterMap Trace.event

def World.results (s : World) : List Result := s.answers.map Prod.snd

def Program.expectedPhase (p : Program) : Phase :=
  match p.use with
  | .single (.value _) => .suspendedYield
  | _ => .completed

end JsProof.Test262.AsyncFromSync
