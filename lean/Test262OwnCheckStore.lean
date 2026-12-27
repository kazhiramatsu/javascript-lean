import Test262OwnCheckSyntax

/-!
Initial intrinsic identities and the ordinary fragment. The partial intrinsic images
are never treated as complete objects. Unknown built-in properties are excluded.
Every literal method has its own allocated function identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | callback (getter : Bool) (method receiver : ObjectId) (args : List V)
  | truth
  | same (value : V)
  | caught (harness : Bool)
  deriving Repr

structure Context where
  vars : ProxyCall.Env := []
  closures : List (ObjectId × Closure) := []
  nextSymbol : Nat := 1
  log : List Event := []
  deriving Repr

abbrev State := Heap Context

def objectProto : ObjectId := 0
def objectCtor : ObjectId := 1
def toPrimitive : SymbolId := 0

def API.id : API → ObjectId
  | .hasOwn => 2
  | .hasOwnProperty => 3
  | .propertyIsEnumerable => 4

def API.arity : API → Nat
  | .hasOwn => 2
  | _ => 1

def methodSlot (api : API) : Key × Descriptor :=
  (key api.name,.data (.object api.id) true false true)

-- Only Object.prototype's two methods, Object.hasOwn, and method
-- lengths/prototype absence are inspectable on built-ins. We compress
-- the untouched Function.prototype link for finding the two methods.
def methodImage (api : API) : Object :=
  { prototype := some objectProto
    properties := [(key "length",.data (num api.arity) false false true)] }

def initial : State :=
  ⟨[{properties := [methodSlot .hasOwnProperty,methodSlot .propertyIsEnumerable]},
    {prototype := some objectProto,properties := [methodSlot .hasOwn]},
    methodImage .hasOwn,methodImage .hasOwnProperty,methodImage .propertyIsEnumerable],{}⟩

def visible (i : ObjectId) (k : Key) : Bool :=
  match i with
  | 0 => decide (k = key "hasOwnProperty") || decide (k = key "propertyIsEnumerable")
  | 1 => decide (k = key "hasOwn")
  | 2 | 3 | 4 => decide (k = key "length") || decide (k = key "prototype")
  | _ => true

def emit (s : State) (e : Event) : State :=
  {s with extra := {s.extra with log := e::s.extra.log}}

def lookup (s : State) (x : String) : Option V := ProxyCall.lookup s.extra.vars x

def lookupId (s : State) (x : String) : Option ObjectId := do
  let .object i ← lookup s x | none
  return i

def declare (s : State) (x : String) (v : V) : Option State := do
  let vars ← ProxyCall.bind s.extra.vars x v
  return {s with extra := {s.extra with vars}}

def fn (s : State) (i : ObjectId) : Option Closure :=
  (s.extra.closures.find? (fun entry => entry.1 == i)).map Prod.snd

def ordinary (s : State) (i : ObjectId) : Option Object := do
  guard (i > 4 && (fn s i).isNone)
  s.node i

def newFunction (s : State) (code : Closure) : ObjectId × State :=
  let (id,t) := s.allocate {}
  (id,{t with extra := {t.extra with closures := (id,code)::t.extra.closures}})

def Init.eval (s : State) : Init → V × State
  | .value v => (v,s)
  | .function f =>
    let (id,t) := newFunction s f
    (.object id,t)

def define (s : State) (i : ObjectId) (k : Key) (d : Objects.Properties.Fields) : Option State := do
  let o ← ordinary s i
  let after ← Objects.Properties.define o k d
  return s.setNode i after

theorem define_applied {s t : State} {i k d} (ok : define s i k d = some t) :
    ∃ o after, ordinary s i = some o ∧ Objects.Properties.Applied o k d after ∧
      t = s.setNode i after := by
  obtain ⟨o,before,ok'⟩ := unpack ok
  obtain ⟨after,hit,done⟩ := unpack ok'
  exact ⟨o,after,before,Objects.Properties.define_iff.mp hit,(Option.some.inj done).symm⟩

def Element.install (s : State) (i : ObjectId) : Element → Option State
  | .field k v =>
    let (value,t) := v.eval s
    define t i k (.full (.fresh value))
  | .getter k body =>
    let (g,t) := newFunction s body
    define t i k {getter := some (some g),enumerable := some true,configurable := some true}
  | .setter k body =>
    let (f,t) := newFunction s body
    define t i k {setter := some (some f),enumerable := some true,configurable := some true}

def build (i : ObjectId) : State → List Element → Option State
  | s,[] => some s
  | s,e::es => do build i (← e.install s i) es

def start (s : State) (x : String) : Intro → Option State
  | .value v => declare s x v
  | .symbol => do
    let t ← declare s x (.symbol s.extra.nextSymbol)
    return {t with extra := {t.extra with nextSymbol := s.extra.nextSymbol+1}}
  | .record items => do
    let (i,t) := s.allocate {prototype := some objectProto}
    declare (← build i t items) x (.object i)
  | .child y => do
    let parent ← lookupId s y
    guard (ordinary s parent).isSome
    let (i,t) := s.allocate {prototype := some parent}
    declare t x (.object i)

-- A descriptor literal has only data entries with distinct field names.
-- Evaluation allocates any function values in source order. Conversion
-- then visits the six possible fields in the standard order.
def initValues : State → List (String × Init) → Option (ProxyCall.Env × State)
  | s,[] => some ([],s)
  | s,(x,v)::entries => do
    let (val,t) := v.eval s
    let (vars,t) ← initValues t entries
    return (← ProxyCall.bind vars x val,t)

def readFields (s : State) (env : ProxyCall.Env) :
    Objects.Properties.Fields → List Objects.Properties.Field → Option Objects.Properties.Fields
  | d,[] => some d
  | d,f::fs => do
    if let some v := ProxyCall.lookup env f.spelling then
      let d ← f.fill (fun i => (fn s i).isSome) d v
      return ← readFields s env d fs
    readFields s env d fs

def install (s : State) (x : String) (k : Key) (attrs : List (String × Init)) :
    Option State := do
  let i ← lookupId s x
  let (env,t) ← initValues s attrs
  let d ← readFields t env {} Objects.Properties.order
  define t i k d

-- A call to the assignment operation only uses fresh Symbols, @@toPrimitive
-- or the ordinary key "hint". No unmodelled Object.prototype slot can match.
def writable (hit : Option Found) : Bool :=
  match hit with
  | none | some ⟨_,.data _ true ..⟩ => true
  | _ => false

def assign (s : State) (i : ObjectId) (k : Key) (v : V) : Option State := do
  guard (ordinary s i).isSome
  guard (writable (← search s i k s.nodes.length))
  let (.normal true,t) ← writeData s k v (.object i) | none
  return t

def symbolOf (s : State) : Option String → Option SymbolId
  | none => some toPrimitive
  | some name => do
    let .symbol tag ← lookup s name | none
    return tag

def writeSymbol (s : State) (x : String) (sym : Option String) (v : Init) :
    Option State := do
  let i ← lookupId s x
  let tag ← symbolOf s sym
  let (value,t) := v.eval s
  assign t i (.symbol tag) value
end JsProof.Test262.OwnCheck
