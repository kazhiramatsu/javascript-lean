import Test262ObjectLocaleSyntax

/-!
Model the two distinct receivers involved in a primitive lookup. GetV
boxes a temporary base. An ordinary strict function sees the supplied
primitive directly. A sloppy function binds its own boxed receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def objectId := 0
def functionId := 1
def booleanId := 2
def localeId := 3
def stringId := 4
def boolStringId := 5
def globalId := 6
def localeKey := key "toLocaleString"
def stringKey := Conversion.toStringKey
def lengthKey := key "length"

inductive Body where
  | method
  | getter (name : String)
  | captured (name : String) (value : V)
  | trial (result : Text)
  deriving Repr, Lean.ToExpr

inductive Event where
  | entered (id : ObjectId) (supplied bound : V)
  | capture (name : String) (value : V) (closure : ObjectId)
  | same (x y : V)
  | test (positive : Bool)
  | rejected
  | checkedWritable (trial : ObjectId)
  deriving Repr, Lean.ToExpr

structure State where
  strict : Bool
  bodies : List (ObjectId × Body) := []
  wrappers : List ObjectId := []
  events : List Event := []
  invalid : Bool := false
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Response := Outcome State V
abbrev ResultOf := Option Response

def blank : Object := {prototype := some objectId}
def fn (name : String) : Object :=
  {prototype := some functionId,properties := [
    (lengthKey,.data (num 0) false false true),(key "name",.data (str name) false false true)]}

def initial (strict : Bool) : World :=
  let root : Object := {properties := [
    (localeKey,.data (.object localeId) true false true),
    (stringKey,.data (.object stringId) true false true)]}
  let proto := blank.put lengthKey (.data (num 0) false false true)
  let boolean := blank.put stringKey (.data (.object boolStringId) true false true)
  ⟨[root,proto,boolean,fn "toLocaleString",fn "toString",fn "toString",blank],{strict}⟩

def realm : Boxing.Realm State :=
  ⟨objectId,fun v => match v with | .primitive (.flag _) => some booleanId | _ => none,
    fun s i _ => {s with wrappers := i::s.wrappers}⟩

def record (h : World) (event : Event) : World :=
  {h with extra := {h.extra with events := event::h.extra.events}}

def closure (h : World) (body : Body) : ObjectId × World :=
  let id := h.nodes.length
  let t := (h.allocate (fn "")).2
  (id,{t with extra := {t.extra with bodies := (id,body)::t.extra.bodies}})

def body (h : World) (id : ObjectId) :=
  (h.extra.bodies.find? (fun pair => pair.1 == id)).map Prod.snd

def callable (h : World) (id : ObjectId) :=
  id == localeId || id == stringId || id == boolStringId || (body h id).isSome

def bindThis (h : World) (v : V) : Option (V × World) := do
  if h.extra.strict then return (v,h)
  if v = .undef ∨ v = .primitive .null then return (.object globalId,h)
  let (.normal i,t) ← Lineage.coerce realm h v | none
  return (.object i,t)

def typeof (h : World) : V → V
  | .object id => str (if callable h id then "function" else "object")
  | v => ObjectBox.typeof ObjectBox.initial v

def userCall (h : World) (id : ObjectId) (v : V) (args : List V) : ResultOf := do
  guard args.isEmpty
  let action ← body h id
  let (bound,t) ← bindThis h v
  let u := record t (.entered id v bound)
  match action with
  | .method => return (.normal (typeof u bound),u)
  | .getter x =>
    let captured := typeof u bound
    let (fn,t) := closure u (.captured x captured)
    return (.normal (.object fn),record t (.capture x captured fn))
  | .captured _ result => return (.normal result,u)
  | .trial s => return (.normal (.primitive (.text s)),u)

def call (id : ObjectId) (v : V) (args : List V) (h : World) : Response :=
  (userCall h id v args).getD (.throwValue .undef,{h with extra := {h.extra with invalid := true}})

def get (h : World) (i : ObjectId) (k : Key) (receiver : V) : ResultOf :=
  Objects.get call h i k receiver h.nodes.length

def tags : Tagging.Operations State where
  realm := realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun h i =>
    {booleanData := i == booleanId || h.extra.wrappers.contains i, callable := callable h i}
  get := get

def stringCall (h : World) (id : ObjectId) (v : V) (args : List V) : ResultOf := do
  guard args.isEmpty
  if id == stringId then return ← Tagging.run tags h v
  if id == boolStringId then
    let .primitive (.flag b) := v | none
    return (.normal (str (if b then "true" else "false")),h)
  userCall h id v args

def inner : Invocation.Operations State := ⟨realm,get,callable,stringCall⟩

def outer : Invocation.Operations State :=
  {inner with call := fun h id v args =>
    if id == localeId then Invocation.locale inner h v else stringCall h id v args}

def reserve (h : World) (x : String) : Option World := do
  let o ← h.node globalId
  guard (binding x && o.extensible && (o.own (key x)).isNone)
  return h.setNode globalId (o.put (key x) (.data .undef true true false))

def put (h : World) (x : String) (v : V) : Option World := do
  let o ← h.node globalId
  let some (.data _ true true false) := o.own (key x) | none
  return h.setNode globalId (o.put (key x) (.data v true true false))

def lookup (h : World) (x : String) : Option V := do
  let o ← h.node globalId
  let some (.data v true true false) := o.own (key x) | none
  return v
end JsProof.Test262.ObjectLocale
