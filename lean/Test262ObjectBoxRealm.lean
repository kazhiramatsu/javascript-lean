import Test262ObjectBoxSyntax

/-!
The observation realm contains distinct intrinsic constructors,
prototypes and valueOf functions. Only modeled slots are observable.
Wrappers retain their original primitive separately from public fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Brand.index : Brand → Nat
  | .ordinary => 0
  | .boolean => 1
  | .number => 2
  | .string => 3
  | .symbol => 4
  | .bigint => 5
  | .function => 6
  | .array => 7

def Brand.prototype (b : Brand) : ObjectId := b.index
def Brand.ctor (b : Brand) : ObjectId := 8 + b.index

def Brand.method (b : Brand) : ObjectId :=
  match b with | .array | .function => 16 | _ => 16+b.index

def Brand.all : List Brand :=
  [.ordinary,.boolean,.number,.string,.symbol,.bigint,.function,.array]

def Brand.label : Brand → String
  | .ordinary => "Object"
  | .boolean => "Boolean"
  | .number => "Number"
  | .string => "String"
  | .symbol => "Symbol"
  | .bigint => "BigInt"
  | .function => "Function"
  | .array => "Array"

def wrapperType : V → Option Brand
  | .primitive (.number _) => some .number
  | .primitive (.flag _) => some .boolean
  | .primitive (.text _) => some .string
  | .primitive (.big _) => some .bigint
  | .symbol _ => some .symbol
  | _ => none

def parent : Brand → Option ObjectId
  | .ordinary => none
  | _ => some Brand.ordinary.prototype

def lengthDescriptor (n : Nat) : Descriptor := .data (num n) false false true

def prototype (b : Brand) : Object :=
  let start : Object := {prototype := parent b}
  let o := start.put (key "constructor") (.data (.object b.ctor) true false true)
  let o := match b with
    | .function | .array => o
    | _ => o.put (key "valueOf") (.data (.object b.method) true false true)
  match b with
  | .array => o.put Assign.lengthKey (Arrays.lengthDesc 0 true)
  | .string => o.put Assign.lengthKey (.data (num 0) false false false)
  | .function => o.put Assign.lengthKey (lengthDescriptor 0)
  | _ => o

def functionObject (n : Nat) : Object := {prototype := some Brand.function.prototype, properties := [(Assign.lengthKey,lengthDescriptor n)]}

def builtin (b : Brand) : Object :=
  let arity := match b with | .symbol => 0 | _ => 1
  (functionObject arity).put (key "prototype") (.data (.object b.prototype) false false false)

inductive Event where
  | convert (mode : Boxing.Mode) (input : V) (result : Objects.Completion ObjectId)
  | same (positive : Bool) (lhs rhs : V)
  | assertion (result : V)
  | caught
  deriving Repr, Lean.ToExpr

structure State where
  locals : List (String × V) := []
  functions : List (ObjectId × V) := []
  wrappers : List (ObjectId × V) := []
  arrays : List ObjectId := []
  symbols : Nat := 0
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State

def initial : World :=
  ⟨Brand.all.map prototype ++ Brand.all.map builtin ++ List.replicate 6 (functionObject 0),{}⟩

def remember (s : State) (i : ObjectId) (v : V) : State :=
  {s with wrappers := (i,v)::s.wrappers}

def realm : Boxing.Realm State :=
  ⟨Brand.ordinary.prototype,fun v => (wrapperType v).map Brand.prototype,remember⟩

def record (h : World) (e : Event) : World :=
  {h with extra := {h.extra with events := e::h.extra.events}}

def convert (h : World) (mode : Boxing.Mode) (v : V) :
    Option (Objects.Outcome State ObjectId) := do
  let r ← Boxing.run realm h mode v
  return (r.result,record r.heap (.convert mode v r.result))

def applyObject (h : World) (mode : Boxing.Mode) (v : V) : Option (V × World) := do
  let (.normal id,t) ← convert h mode v | none
  return (.object id,t)

def wrapped (h : World) (i : ObjectId) :=
  (h.extra.wrappers.find? fun p => p.1 == i).map Prod.snd

def functionResult (h : World) (i : ObjectId) :=
  (h.extra.functions.find? fun p => p.1 == i).map Prod.snd

def lookup (h : World) (x : String) : Option V :=
  (h.extra.locals.find? fun p => p.1 == x).map Prod.snd

def put (h : World) (x : String) (v : V) : World :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

def callable (h : World) (i : ObjectId) : Bool :=
  i == Brand.function.prototype || (8 ≤ i && i < 22) || (functionResult h i).isSome

def generated (h : World) (v : V) : V × World :=
  let id := h.nodes.length
  let fn := (functionObject 0).put (key "prototype")
    (.data (.object (id+1)) true false false)
  let proto : Object := {prototype := some Brand.ordinary.prototype, properties := [(key "constructor",.data (.object id) true false true)]}
  let t := (h.allocate fn).2
  let t := (t.allocate proto).2
  (.object id,{t with extra := {t.extra with functions := (id,v)::t.extra.functions}})

def freshSymbol (h : World) : V × World :=
  (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols+1}})

def literalObject (h : World) (fields : List (Key × V)) : V × World :=
  let start : Object := {prototype := some Brand.ordinary.prototype}
  let (id,t) := h.allocate (fields.foldl (fun o entry => o.put entry.1 (.fresh entry.2)) start)
  (.object id,t)

def literalArray (h : World) (items : List V) : Option (V × World) := do
  let o ← Arrays.literal (some Brand.array.prototype) (items.map some)
  let (id,t) := h.allocate o
  return (.object id,{t with extra := {t.extra with arrays := id::t.extra.arrays}})
end JsProof.Test262.ObjectBox
