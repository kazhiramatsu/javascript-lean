import Test262AsyncGeneratorGetterLaunch

/-!
Each custom continuation uses the capability of its syntactic site. Their tokens match their ids until adoption creates another pair. The pending constructor read never subscribes on the broken promise. Reuse of the ordinary native path is reserved for assimilation, forwarding and the terminal pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job)

def completedRequest (c : Client) (request : Nat) (v : Values.Datum) (done : Bool) : Plan :=
  ({c with result := some ⟨request,v,done⟩},[fulfil request (object request)])

def checkReject (p : Program) (c : Client) (child : Nat) (blocked : Bool) :
    Async.Outcome → Option Plan
  | .rejected (.object id) =>
    let before := if blocked then [Test.mk (.flag c.marked) (.flag true)] else []
    c.checked p.source id child p.message before []
  | .fulfilled _ => some (c,[rejectWith child (.testError child)])
  | _ => none

def checkCatch (p : Program) (c : Client) (expected : Expected)
    (r : Async.Outcome) : Option Plan := do
  let id ← c.caught
  let out ← c.answer r
  c.checked p.source id 4 p.message [] (out.tests expected)

def dispatch (p : Program) (c : Client) (id : Nat) (r : Async.Outcome) : Option Plan :=
  match p.position,id,r with
  | .unopened,2,r => checkReject p c 2 false r
  | .completed _,2,.fulfilled (.scalar .undef) =>
    some (completedRequest {c with marked := true} 2 .undef true)
  | .completed first,3,r => barrier c first p.source.message r
  | .completed _,5,r => checkReject p c 5 true r
  | .yielding ..,1,.fulfilled (.scalar v) => some (completedRequest c 1 v false)
  | .yielding _ replacement _,3,r => recover c p.source.message replacement r
  | .yielding ..,6,.fulfilled (.scalar v) => some (completedRequest c 6 v true)
  | .yielding _ _ expected,4,r => checkCatch p c expected r
  | _,_,_ => none

def decode (p : Program) (c : Client) : Job → Option Plan
  | (.reaction cap (.thenPair .absent .absent),r) => do
    guard (cap.token = cap.dest)
    dispatch p c cap.dest r
  | job => some (c,[.native job])

def handle (p : Program) (s : State) (j : Job) : Option State := do
  enact s.world (← decode p s.client j)

def pop (s : State) := {s with world := PromiseMethod.pop s.world}

def Program.engine (p : Program) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,handle p⟩

def Program.run (p : Program) (n : Nat) : Option State := do
  p.engine.run (← p.launch) n

def Program.Execution (p : Program) (js : List Job) (t : State) :=
  ∃ s, p.launch = some s ∧ Reactions.Runs p.engine s js t

def Program.Passes (p : Program) := ∃ js t, p.Execution js t ∧ t.world.verdict = .complete

end JsProof.Test262.AsyncGeneratorGetter
