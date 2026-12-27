import Test262ObjectLineageCreate

/-!
Ordinary constructors, explicit receiver writes, nested method allocation
and a projection of the arguments object. Uses of arguments have no named
parameters, so strict and mapped arguments agree on every observed key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)

def argumentsObject (h : World) (args : List V) : V × World :=
  let props := (Assign.lengthKey,.data (num args.length) true false true) ::
    Arrays.cells 0 (args.map some)
  allocate h {prototype := objectParent,properties := props}

def localValue (h : World) (x : String) : List String → List V → Option V
  | [],_ => lookup h x
  | p::ps,args =>
    if p == x then some (args.head?.getD .undef)
    else localValue h x ps args.tail

structure Frame where
  self : ObjectId
  params : List String
  args : List V
  arguments : V

def initField (frame : Frame) (h : World) : Init → Option World
  | .copy field x => do
    let v ← localValue h x frame.params frame.args
    write h frame.self (key field) v
  | .args field => write h frame.self (key field) frame.arguments
  | .reader p =>
    let (fn,t) := methodObject h (.reader p)
    write t frame.self (key "valueOf") fn
  | .capture field x => do
    let v ← localValue h x frame.params frame.args
    let (fn,t) := methodObject h (.captured v)
    write t frame.self (key field) fn
  | .note dest => do
    let (.normal v,t) ← query h false (.object frame.self) | none
    assign t dest v

def runInits (f : Frame) (h : World) : List Init → Option World
  | [] => some h
  | x::xs => do runInits f (← initField f h x) xs

def prototypeFor (h : World) (id fallback : ObjectId) : Option ObjectId := do
  match ← read h id (key "prototype") with
  | .object proto =>
    guard (proto != globalId)
    return proto
  | _ => return fallback

def writesName : Init → Bool
  | .copy p _ | .args p | .capture p _ => p == "name"
  | _ => false

def ordinary (h : World) (other : ObjectId) (params : List String)
    (body : List Init) (args : List V) : ResultOf := do
  let proto ← prototypeFor h other Brand.ordinary.prototype
  -- An inherited non-writable name on a function is outside this
  -- projection. Never install a field by pretending it is absent.
  if body.any writesName then
    guard (!callable h proto && !(← Lineage.contains h proto Brand.function.prototype))
  let (id,t) := h.allocate (Boxing.blank proto)
  let (values,t) := argumentsObject t args
  let u ← runInits ⟨id,params,args,values⟩ t body
  return (.normal (.object id),u)

def objectConstruction (h : World) (other : ObjectId) (args : List V) : ResultOf := do
  let mode ← if other == Brand.ordinary.ctor then some Boxing.Mode.construct
    else (prototypeFor h other Brand.ordinary.prototype).map Boxing.Mode.derived
  let t ← Boxing.run realm h mode (args.head?.getD .undef)
  return (t.result.map Objects.Value.object,t.heap)

def sameBrand (v : V) (id : ObjectId) : Bool :=
  match ObjectBox.wrapperType v with
  | some .string => id == Brand.string.ctor
  | some .boolean => id == Brand.boolean.ctor
  | some .number => id == Brand.number.ctor
  | _ => false

def native (h : World) (id : ObjectId) (args : List V) : ResultOf := do
  if let [v] := args then
    if sameBrand v id then
      let t ← Lineage.coerce realm h v
      return t.map Objects.Value.object
  -- Only the ordinary [[Prototype]] and ordinary data fields are
  -- observable here. No date, regexp or error slot getter is admitted.
  let allowed : Bool := match args with
    | [] => id == extraCtor 1 || id == extraCtor 2
    | [.primitive (.number _)] => id == extraCtor 0
    | _ => false
  guard allowed
  let .object proto ← read h id (key "prototype") | none
  let (x,t) := allocate h (Boxing.blank proto)
  return (.normal x,t)

def construct (h : World) (target : V) (other : Option V) (args : List V) : ResultOf := do
  let replacement := other.getD target
  if !constructible h target then return (.typeError,h)
  if !constructible h replacement then return (.typeError,h)
  if rejectsConstruction target then return (.typeError,h)
  let .object id := target | none
  let .object actual := replacement | none
  if id == Brand.ordinary.ctor then return ← objectConstruction h actual args
  match function h id with
  | some .subclass =>
    -- The unmodified default derived constructor forwards all arguments
    -- with the current NewTarget to its direct superclass Object.
    guard ((← h.node id).prototype == some Brand.ordinary.ctor)
    objectConstruction h actual args
  | some (.ordinary params body) => ordinary h actual params body args
  | some _ => none
  | none =>
    guard (id == actual)
    native h id args

def call (h : World) (target : V) (args : List V) : ResultOf := do
  if !isCallable target then return (.typeError,h)
  let .object id := target | none
  if id == Brand.ordinary.ctor then
    let t ← Boxing.run realm h .call (args.head?.getD .undef)
    return (t.result.map Objects.Value.object,t.heap)
  match function h id with
  | some .arguments =>
    let (v,t) := argumentsObject h args
    return (.normal v,t)
  | some .subclass => return (.typeError,h)
  | _ => none
where
  isCallable : V → Bool
    | .object i => callable h i
    | _ => false

def overrideValue (h : World) : Option Operand → Option (Option V × World)
  | none => some (none,h)
  | some x => do
    let (v,t) ← operand h x
    return (some v,t)

def invoke (h : World) (kind : Invocation) (fn : V) (args : List V) : ResultOf := do
  match kind with
  | .direct => construct h fn none args
  | .call => call h fn args
  | .reflect replacement =>
    let (other,t) ← overrideValue h replacement
    let (result,u) ← construct t fn other args
    return (result,record u (.reflected fn other result))
end JsProof.Test262.ObjectLineage
