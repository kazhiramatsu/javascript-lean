import Test262ObjectLineageSyntax

/-!
Projection of a fresh Script realm. Core intrinsic identities come from
ObjectBox. Other native error constructors inherit from Error. Their
prototype objects inherit from Error.prototype. A Script global uses a
separate ordinary host prototype inheriting from Object.prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)

inductive Event where
  | get (reflect : Bool) (target : V) (result : Objects.Completion V)
  | membership (receiver input : V) (result : Objects.Completion Bool)
  | reflected (target : V) (other : Option V) (result : Objects.Completion V)
  | created (proto : V) (result : Objects.Completion V)
  | same (positive : Bool) (lhs rhs : V)
  | assertion (result : V)
  | caught
  deriving Repr, Lean.ToExpr

inductive Method where
  | captured (value : V)
  | reader (field : String)
  deriving Repr, Lean.ToExpr

structure State where
  locals : List (String × V) := []
  classes : List String := []
  functions : List (ObjectId × FunctionKind) := []
  methods : List (ObjectId × Method) := []
  created : List ObjectId := []
  symbols : Nat := 0
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Response := Outcome State V
abbrev ResultOf := Option Response

def realm : Boxing.Realm State :=
  ⟨Brand.ordinary.prototype,ObjectBox.realm.wrapperPrototype,fun s _ _ => s⟩

def isPrototypeId : ObjectId := 22
def dateNow : ObjectId := 23
def mathId : ObjectId := 24
def jsonId : ObjectId := 25
def hostId : ObjectId := 26
def globalId : ObjectId := 27

def otherNames : List String := ["Date","RegExp","Error","EvalError","RangeError",
    "ReferenceError","SyntaxError","TypeError","URIError","AggregateError"]
def extraPrototype (i : Nat) := 28+i
def extraCtor (i : Nat) := 38+i
def objectParent := some Brand.ordinary.prototype
def functionParent := some Brand.function.prototype

def extraProto (i : Nat) : Object :=
  {prototype := if i > 2 then some (extraPrototype 2) else objectParent
   properties := [(key "constructor",.data (.object (extraCtor i)) true false true)]}

def extraFunction (i : Nat) : Object :=
  let arity := if i == 0 then 7 else if i == 1 || i == 9 then 2 else 1
  let parent := if i > 2 then some (extraCtor 2) else functionParent
  let o := {(ObjectBox.functionObject arity) with prototype := parent}
  let o := o.put (key "prototype") (.data (.object (extraPrototype i)) false false false)
  if i == 0 then o.put (key "now") (.data (.object dateNow) true false true) else o

def initial : World :=
  let fn := fun arity => ObjectBox.functionObject arity
  let obj : Object := {prototype := objectParent}
  let global : Object := {prototype := some hostId}
  let head := (ObjectBox.prototype .ordinary).put (key "isPrototypeOf")
    (.data (.object isPrototypeId) true false true)
  let indices := List.range otherNames.length
  ⟨[head] ++ ObjectBox.initial.nodes.tail ++ [fn 1,fn 0,obj,obj,obj,global] ++
    indices.map extraProto ++ indices.map extraFunction,{}⟩

def builtin (x : String) : Option ObjectId := do
  if x == "Math" then return mathId
  if x == "JSON" then return jsonId
  if let some b := Brand.all.find? (fun b => b.label == x) then return b.ctor
  let i := otherNames.idxOf x
  guard (i < otherNames.length)
  return extraCtor i

def record (h : World) (event : Event) : World :=
  {h with extra := {h.extra with events := event::h.extra.events}}

def lookup (h : World) (x : String) : Option V :=
  (h.extra.locals.find? fun p => p.1 == x).map Prod.snd

def put (h : World) (x : String) (v : V) : World :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

def assign (h : World) (x : String) (v : V) : Option World := do
  guard (lookup h x).isSome
  return put h x v

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  -- Script global var bindings live in the name store. They cannot
  -- be read as projected heap fields, directly or through an alias.
  guard (i != globalId)
  match ← Objects.search h i k h.nodes.length with
  | none => return .undef
  | some ⟨_,.data value ..⟩ => return value
  | _ => none

def write (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set (fun _ _ _ s => (.typeError,s))
      h i k v (.object i) h.nodes.length | none
  return t

def function (h : World) (i : ObjectId) : Option FunctionKind :=
  (h.extra.functions.find? fun p => p.1 == i).map Prod.snd

def method (h : World) (i : ObjectId) : Option Method :=
  (h.extra.methods.find? fun p => p.1 == i).map Prod.snd

def generated (h : World) (kind : FunctionKind) : V × World :=
  let id := h.nodes.length
  let arity := match kind with
    | .ordinary params _ => params.length
    | .sum .. => 2
    | _ => 0
  let derived := match kind with | .subclass => true | _ => false
  let parent := if derived then some Brand.ordinary.ctor else functionParent
  let base := {(ObjectBox.functionObject arity) with prototype := parent}
  let fn := base.put (key "prototype") (.data (.object (id+1)) (!derived) false false)
  let proto : Object := {prototype := objectParent, properties := [(key "constructor",.data (.object id) true false true)]}
  let t := ((h.allocate fn).2.allocate proto).2
  (.object id,{t with extra := {t.extra with functions := (id,kind)::t.extra.functions}})

def methodObject (h : World) (m : Method) : V × World :=
  let id := h.nodes.length
  let fn := (ObjectBox.functionObject 0).put (key "prototype")
      (.data (.object (id+1)) true false false)
  let proto : Object := {prototype := objectParent, properties := [(key "constructor",.data (.object id) true false true)]}
  let t := ((h.allocate fn).2.allocate proto).2
  (.object id,{t with extra := {t.extra with methods := (id,m)::t.extra.methods}})

def callable (h : World) (i : ObjectId) : Bool :=
  i == Brand.function.prototype || (8 ≤ i && i ≤ dateNow) ||
    (extraCtor 0 ≤ i && i < extraCtor otherNames.length) || (function h i).isSome ||
    (method h i).isSome

def constructible (h : World) : V → Bool
  | .object i =>
    callable h i && i != Brand.function.prototype && !(16 ≤ i && i ≤ dateNow)
  | _ => false

-- §20.4.1.1 and §21.2.1.1. Both functions implement [[Construct]].
-- They can be NewTarget. Each rejects construction in its own body.
def rejectsConstruction : V → Bool
  | .object i => i == Brand.symbol.ctor || i == Brand.bigint.ctor
  | _ => false
end JsProof.Test262.ObjectLineage
