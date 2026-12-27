import Test262YieldResume

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

/-!
A generator with two requests. A suspended frame is kept separate from
the Script environment while the caller checks the yield result. The
two methods share a heap and the captured globals. Only a successful
next request can reach the statements following the assignment.
-/

inductive Form where
  | assignment (result source : String)
  | loop (counter : String)
  deriving Repr, Lean.ToExpr

structure Body where
  form : Form
  input : Expr
  target : Pattern
  inside : List Observation
  after : List Observation
  deriving Repr, Lean.ToExpr

inductive Request where
  | next (v : Value)
  | leave (v : Value)
  deriving Repr, Lean.ToExpr

structure Task where
  setup : List Preparation
  routine : Option String
  generator : String
  body : Body
  first : Option String
  between : List Observation
  request : Request
  result : Option String
  expected : Option Error
  after : List Observation
  deriving Repr, Lean.ToExpr

structure Suspended where
  pause : Pause
  bindings : List (String × Option Value)
  loop : Option Cursor

def enter (strict : Bool) (b : Body) : Action (Pause × Option Cursor) := do
  require (← snapshot).locals.isEmpty
  match b.form with
  | .assignment lhs name =>
    changeState (fun s => {s with locals := [(lhs,some .undef),(name,some .undef)]})
    let source ← expression name b.input
    initLocal name source
    let v ← readName name
    return (← locate strict 24 b.target v [], none)
  | .loop counter =>
    changeState (fun s => {s with locals := [(counter,some (.num 0))]})
    let v ← expression "" b.input
    let .array [x] ← acquire v | unsupported
    let some (item,next) ← step true (.array [x]) | unsupported
    return (← locate strict 24 b.target item [], some next)

def firstRequest (strict : Bool) (b : Body) : Action Suspended := do
  let (pause,loop) ← enter strict b
  let s ← snapshot
  changeState (fun t => { t with locals := [] })
  return ⟨pause,s.locals,loop⟩

def inBody (counter : String) (o : Observation) : Action Unit := do
  if let .basic (.bump x) := o then
    if x = counter then
      let .num n ← readName counter | unsupported
      require (decide (n < 9007199254740991))
      return ← initLocal x (.num (n+1))
  observe false o

def finishLoop (b : Body) (counter : String) (outer : Cursor) : Action Unit := do
  commands (inBody counter) b.inside
  let .none ← step true outer | unsupported
  commands (inBody counter) b.after

def proceed (strict : Bool) (b : Body) (s : Suspended) (v : Value) : Action Unit := do
  match b.form,s.loop with
  | .assignment result source,none =>
    let operand ← readName source
    continueWith strict s.pause v
    initLocal result operand
    commands (observe false) b.after
  | .loop counter,some outer =>
    protect outer (continueWith strict s.pause v)
      (finishLoop b counter outer)
  | _,_ => unsupported

def Suspended.active (s : Suspended) : Pause :=
  { s.pause with enclosing := s.pause.enclosing ++ s.loop.toList }

def request (strict : Bool) (b : Body) (s : Suspended) : Request → Action Value
  | .leave v => returning s.active v
  | .next v => do
    proceed strict b s v
    pure .undef

-- Restore the caller's locals for both normal and abrupt completions.
def resumeBody (s : Suspended) (a : Action Value) : Action Value :=
  ⟨fun caller => match a.run {caller with locals := s.bindings} with
    | none => none
    | some (result,t) => some (result,{ t with locals := caller.locals })⟩

def publish (dest : Option String) (v : Value) (done : Bool) : Action Unit := do
  let result ← allocate (.object [(.name "value",.data v true),(.name "done",.data (.flag done) true)])
  if let some x := dest then
    let .mutable _ ← resolve true x | unsupported
    writeGlobal x result

def getResult (strict : Bool) (p : Task) (s : Suspended) : Action Unit := do
  let v ← resumeBody s (request strict p.body s p.request)
  publish p.result v true

def secondRequest (strict : Bool) (p : Task) (s : Suspended) : Action Unit :=
  match p.expected with
  | none => getResult strict p s
  | some e => observeFailure e (getResult strict p s)

def Task.begin (p : Task) : State := {globals := initialVars p.setup, reserved := p.routine.toList}

def start (p : Task) : Action Unit := do
  commands declaration p.setup
  let .mutable x ← resolve true p.generator | unsupported
  -- The handle is fresh and confined to the three checked uses. Its
  -- control state is represented by Suspended, never by source text.
  writeGlobal x (← allocate (.generator none))

def execute (strict : Bool) (p : Task) : Action Unit := do
  start p
  let s ← firstRequest strict p.body
  publish p.first .undef false
  commands (observe false) p.between
  secondRequest strict p s
  commands (observe false) p.after

def Task.check (p : Task) (strict : Bool) : Bool :=
  match (execute strict p).run p.begin with
  | some (.ok (),_) => true
  | _ => false

def Task.all (p : Task) := p.check false && p.check true

end JsProof.Test262.Destructuring.Yielding
