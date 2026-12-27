import Test262ForOfRead

/-!
State visible during a single for-of step. The protocol accesses
next, done and value in that order. The body assigns its head before
checking the suspended iterator. Explicit counters are separate from
the semantic events for property lookup and invocation.

The protected generator has an unconditional inner throw following
its yield and a normal counter update in finally. Its trailing throw
is unreachable on both admitted resumptions, as proved separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
inductive Count where
  | starts | returns | gets | loops | finalized
  deriving DecidableEq, Lean.ToExpr

structure Probe where
  field : Count
  expected : Nat
  message : Option Text
  deriving DecidableEq, Lean.ToExpr

inductive Lookup where
  | missing
  | getterNull
  | getterError (reason : Fault)
  | number (n : Nat)
  | text (s : Text)
  | method (countReturns : Bool) (result : ReturnResult)
  deriving DecidableEq, Lean.ToExpr

inductive Next where
  | answer (x : Scalar)
  | error (reason : Fault)
  | valueError (reason : Fault)
  deriving DecidableEq, Lean.ToExpr

structure ObjectCode where
  starts : Bool
  next : Next
  lookup : Lookup
  deriving DecidableEq, Lean.ToExpr

inductive Producer where
  | throwing (reason : Fault)
  | protectedYield (inner after : Fault)
  | object (code : ObjectCode)
  deriving DecidableEq, Lean.ToExpr

inductive Expect where
  | test | typeError
  deriving DecidableEq, Lean.ToExpr

inductive Surround where
  | top
  | label
  | invoke
  | recover
  | expect (error : Expect)
  deriving DecidableEq, Lean.ToExpr

structure Plan where
  producer : Producer
  pre : List Probe
  scope : Surround
  during : List Probe
  transfer : Exit
  post : List Probe
  deriving DecidableEq, Lean.ToExpr

inductive Event where
  | next
  | done
  | value
  | head (x : Scalar)
  | getReturn
  | callReturn
  deriving DecidableEq

structure Seen where
  probe : Probe
  actual : Nat
  deriving DecidableEq

structure State where
  g : Cursor
  starts : Nat := 0
  returns : Nat := 0
  gets : Nat := 0
  loops : Nat := 0
  head : Option Scalar := none
  trace : List Event := []
  observed : List Seen := []
  deriving DecidableEq

def State.emit (w : State) (e : Event) := {w with trace := w.trace ++ [e]}

def State.counter (w : State) : Count → Nat
  | .starts => w.starts
  | .returns => w.returns
  | .gets => w.gets
  | .loops => w.loops
  | .finalized => w.g.finalized

def inspect (w : State) : List Probe → List Seen
  | [] => []
  | p :: ps => ⟨p,w.counter p.field⟩ :: inspect w ps

def approved : List Seen → Bool
  | [] => true
  | x :: xs => sameNat x.actual x.probe.expected && approved xs

def initialized : Producer → State
  | .throwing err => {g := .start ⟨[],some err,false⟩}
  | .protectedYield inner _ => {g := .start ⟨[.undef],some inner,true⟩}
  | .object _ => {g := .start ⟨[],none,false⟩}

def protocol : Next → State → Pull × State
  | .error e,w => (.failed e,w)
  | .valueError e,w => (.failed e,(w.emit .done).emit .value)
  | .answer x,w => (.item x,(w.emit .done).emit .value)

def acquire : Lookup → State → ReturnMethod × State
  | .missing,w => (.absent,w)
  | .getterNull,w => (.absent,{w with gets := w.gets+1})
  | .getterError e,w => (.getterThrows e,w)
  | .number _,w | .text _,w => (.nonCallable,w)
  | .method ..,w => (.callable,w)

def invoke : Lookup → State → ReturnResult × State
  | .method count result,w =>
    (result,if count then {w with returns := w.returns+1} else w)
  | _,w => (.thrown .typeError,w)

def CleanupFor (code : Producer) : Cleanup State where
  get s :=
    let t := s.emit .getReturn
    match code with
    | .object ob => acquire ob.lookup t
    | _ => (.callable,t)
  call s :=
    let t := s.emit .callReturn
    match code with
    | .object ob => invoke ob.lookup t
    | _ => (.object,{t with g := t.g.close})

def pull (producer : Producer) (s : State) : Pull × State :=
  let w := s.emit .next
  match producer with
  | .object ob =>
    let t := if ob.starts then {w with starts := w.starts+1} else w
    protocol ob.next t
  | _ =>
    let (outcome,g) := w.g.pull
    let t := {w with g,starts := g.opened}
    match outcome with
    | .failed e => (.failed e,t)
    | .done => (.done,t.emit .done)
    | .item v => (.item v,(t.emit .done).emit .value)

def beforeBody (value : Scalar) (w : State) : State :=
  {w.emit (.head value) with head := some value}

def doBody (plan : Plan) (value : Scalar) (w : State) : Exit × State :=
  let t := beforeBody value w
  let seen := inspect t plan.during
  let u := {t with observed := t.observed ++ seen}
  if approved seen then
    (plan.transfer.fill (some (.num (u.loops+1))),{u with loops := u.loops+1})
  else (.raised (.test none),u)

def engine (plan : Plan) : Engine State :=
  ⟨pull plan.producer,doBody plan,CleanupFor plan.producer⟩

end JsProof.Test262.ForOf.Close
