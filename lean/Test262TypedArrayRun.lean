import Test262TypedArrayExpr
import Test262PropertyHelper

/-! Evaluate the callee before its arguments (§13.3.6). In particular
an absent property yields undefined. Reading its .call fails before any
argument expression, whereas calling undefined directly first evaluates
the argument list. Function.prototype.call supplies the original receiver.
Every assertion records its actual completion in source order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects

def typeName (h : Store) : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.text _) => "string"
  | .primitive (.big _) => "bigint"
  | .primitive (.number _) => "number"
  | .symbol _ => "symbol"
  | .object id => if h.callable (.object id) then "function" else "object"

def beforeArgs : Dispatch → Observation → Option Cause
  | _,.fail why => some why
  | .call,.returned (.primitive .undef)
  | .call,.returned (.primitive .null) => some .reference
  | _,_ => none

def call (h : Store) (fn receiver : V) (args : List V) : Option Observation := do
  if !h.callable fn then return .fail .callable
  let .object id := fn | none
  let obj ← h.node id
  match obj with
  | .abstractCtor => return .fail .abstractBody
  | .method e => enter h receiver args e.route
  | _ => none

def dispatch (h : Store) (fn base : V) (args : List V) : Dispatch → Option Observation
  | .construct =>
    if !h.constructible fn then some (.fail .constructor)
    else if fn = Objects.Value.object abstractId then some (.fail .abstractBody)
    else none
  | .direct => call h fn base args
  | .call => do
    guard (h.callable fn)
    match args with
    | [] => call h fn .undef []
    | receiver :: rest => call h fn receiver rest

def invoke (h : Store) (kind : Dispatch) (r : Ref) (args : List Atom) :
    Option (Observation × Store) := do
  let (observed,base) ← r.get h
  if let some why := beforeArgs kind observed then return (.fail why,h)
  let .returned fn := observed | none
  let (actuals,t) ← values h args
  return (← dispatch t fn base actuals kind,t)

def Probe.eval (h : Store) : Probe → Option (Observation × Store)
  | .read r => do return ((← r.get h).1,h)
  | .typeOf r => do
    let (observed,_) ← r.get h
    match observed with
    | .fail why => return (.fail why,h)
    | .returned v => return (.returned (string (typeName h v)),h)
  | .invoke kind r args => TypedArrayBrands.invoke h kind r args

def Store.declare (h : Store) (name : String) (v : V) : Store :=
  {h with locals := (name,v) :: h.locals}

def step (h : Store) : Statement → Option (Option Observation × Store)
  | .bind name initial => do
    guard (h.lookup name = none)
    let (v,t) ← initial.eval h
    return (none,t.declare name v)
  | .throws actual => do
    let (.fail why,t) ← actual.eval h | none
    return (some (.fail why),t)
  | .same actual expected => do
    let (.returned v,r) ← actual.eval h | none
    let (u,t) ← expected.eval r
    guard (Properties.same v u)
    return (some (.returned v),t)

def record : Option Observation → List Observation → List Observation
  | none,trace => trace
  | some observation,trace => observation :: trace

def run (h : Store) : Program → Option (List Observation × Store)
  | [] => some ([],h)
  | s :: ss => do
    let (event,r) ← step h s
    let (trace,t) ← run r ss
    return (record event trace,t)

def check (program : Program) : Bool := (run {} program).isSome

end JsProof.Test262.TypedArrayBrands
