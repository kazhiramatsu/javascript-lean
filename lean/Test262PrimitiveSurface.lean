import Test262PrimitiveHome
import ObjectPrototypeAPI
import ObjectArrayDefine
import Test262PropertyHelper

/-! A pristine intrinsic graph projected to the names observed by the
Script. The global binding, its prototype and the two distinguished
keys come from one inventory, independent of asserted values or flags.
An extra named global may be present in addition to the shared prefix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.PrimitiveSurface
open Objects
open PrimitiveHome (key tagKey)

inductive Entry where
  | date | function | boolean | regexp
  | base | aggregateError | array | arrayBuffer | atomics | bigInt | finalizationRegistry
  | iterator | json | map | math | number | reflect | set
  | sharedArrayBuffer | symbol | weakMap | weakRef | weakSet
  deriving Repr, Lean.ToExpr, DecidableEq

def Entry.name : Entry → String
  | .date => "Date"
  | .function => "Function"
  | .boolean => "Boolean"
  | .regexp => "RegExp"
  | .base => "Object"
  | .aggregateError => "AggregateError"
  | .array => "Array"
  | .arrayBuffer => "ArrayBuffer"
  | .atomics => "Atomics"
  | .bigInt => "BigInt"
  | .finalizationRegistry => "FinalizationRegistry"
  | .iterator => "Iterator"
  | .json => "JSON"
  | .map => "Map"
  | .math => "Math"
  | .number => "Number"
  | .reflect => "Reflect"
  | .set => "Set"
  | .sharedArrayBuffer => "SharedArrayBuffer"
  | .symbol => "Symbol"
  | .weakMap => "WeakMap"
  | .weakRef => "WeakRef"
  | .weakSet => "WeakSet"

def entry : String → Option Entry
  | "Date" => some .date
  | "Function" => some .function
  | "Boolean" => some .boolean
  | "RegExp" => some .regexp
  | "Object" => some .base
  | "AggregateError" => some .aggregateError
  | "Array" => some .array
  | "ArrayBuffer" => some .arrayBuffer
  | "Atomics" => some .atomics
  | "BigInt" => some .bigInt
  | "FinalizationRegistry" => some .finalizationRegistry
  | "Iterator" => some .iterator
  | "JSON" => some .json
  | "Map" => some .map
  | "Math" => some .math
  | "Number" => some .number
  | "Reflect" => some .reflect
  | "Set" => some .set
  | "SharedArrayBuffer" => some .sharedArrayBuffer
  | "Symbol" => some .symbol
  | "WeakMap" => some .weakMap
  | "WeakRef" => some .weakRef
  | "WeakSet" => some .weakSet
  | _ => none

def Entry.singleton : Entry → Bool
  | .atomics | .json | .math | .reflect => true
  | _ => false

def Entry.tagged : Entry → Bool
  | .date | .function | .boolean | .regexp
  | .base | .number | .aggregateError | .array | .iterator => false
  | _ => true

theorem indexed (x : Entry) : entry x.name = some x := by cases x <;> rfl

theorem registered (x : Entry) :
    x.singleton = true ∨ (Properties.intrinsicArity x.name).isSome = true := by
  cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

-- Reuse the first ten identities of PrimitiveHome. The projection
-- extends this single realm with Function, Error, Error.prototype,
-- and at most one additional standard global and its prototype.
def Entry.id : Entry → ObjectId
  | .base => 1
  | .bigInt => 2
  | .function => 10
  | .symbol => 8
  | _ => 13

def Entry.proto : Entry → ObjectId
  | .base => 3
  | .bigInt => 5
  | .function => 4
  | .symbol => 9
  | _ => 14

def link (id : ObjectId) := Descriptor.data (.object id) true false true
def tag (x : Entry) := Objects.Value.primitive (.text (Assignments.ascii x.name))
def metadata (x : Entry) := Descriptor.data (tag x) false false true

def global (x : Entry) : Object :=
  let h := PrimitiveHome.contents .current .global
  let h := (h.put (key "Function") (link 10)).put (key "Error") (link 11)
  if x.id = 13 then h.put (key x.name) (link 13) else h

def ctor (parent prototype : ObjectId) : Object :=
  {prototype := some parent,properties :=
    [(key "prototype",.data (.object prototype) false false false)]}

def builtin (x : Entry) : Object :=
  if x.singleton then {prototype := some 3,properties := [(tagKey,metadata x)]}
  else ctor (if x = .aggregateError then 11 else 4) 14

def prototype (x : Entry) : Object :=
  let o : Object := {prototype := some (if x = .aggregateError then 12 else 3)}
  -- Iterator.prototype has accessor properties outside this profile.
  if x = .iterator then o else
  let items := if x = .array then [(Assign.lengthKey,Arrays.lengthDesc 0 true)] else []
  let suffix := if x.tagged then [(tagKey,metadata x)] else []
  {o with properties := items ++ (key "constructor",link 13) :: suffix}

def objectPrototype :=
  let home := PrimitiveHome.contents .current .objectProto
  ((home.put (key "constructor") (link 1)).put (key "hasOwnProperty") (link 15))

def functionPrototype :=
  (PrimitiveHome.contents .current .functionProto).put (key "constructor") (link 10)

def realm (x : Entry) : Heap Unit :=
  let home := PrimitiveHome.contents .current
  ⟨[global x,home .object,home .big,
    objectPrototype,functionPrototype,
    home .proto,home .valueOf,home .toString,home .symbol,home .symbolProto,
    ctor 4 4,ctor 4 12,{prototype := some 3},builtin x,prototype x,{prototype := some 4}],()⟩

def root (x : Entry) : Object :=
  match x with
  | .function => ctor 4 4
  | .base => PrimitiveHome.contents .current .object
  | .bigInt => PrimitiveHome.contents .current .big
  | .symbol => PrimitiveHome.contents .current .symbol
  | _ => builtin x

def instanceSide (x : Entry) : Object :=
  match x with
  | .function => functionPrototype
  | .base => objectPrototype
  | .bigInt => PrimitiveHome.contents .current .proto
  | .symbol => PrimitiveHome.contents .current .symbolProto
  | _ => prototype x

theorem root_node (x : Entry) : (realm x).node x.id = some (root x) := by cases x <;> rfl

theorem proto_node (x : Entry) : (realm x).node x.proto = some (instanceSide x) := by
  cases x <;> rfl

def Reads (h : Heap Unit) (id : ObjectId) (k : Key) (v : Objects.Value) :=
  ∀ call : Calls Unit, Get call h id k (.object id) 1 (.normal v,h)

theorem reads {h : Heap Unit} {id : ObjectId} {k : Key} {v : Objects.Value} {o : Object}
    {w e c : Bool} (found : h.node id = some o) (own : o.own k = some (.data v w e c)) :
    Reads h id k v := fun _ => ⟨_,.own found own,.data⟩

theorem binding (x : Entry) : Reads (realm x) 0 (key x.name) (.object x.id) := by
  apply reads (w:=true) (c:=true) (e:=false) (o:=global x) rfl
  cases x <;> rfl

theorem instance_link (x : Entry) (ok : x.singleton = false) :
    Reads (realm x) x.id (key "prototype") (.object x.proto) := by
  apply reads (w:=false) (c:=false) (e:=false) (root_node x)
  cases x <;> first | rfl | cases ok

theorem shared_tag (x : Entry) :
    Reads (realm x) 0 (key "Symbol") (.object 8) ∧
    Reads (realm x) 8 (key "toStringTag") (.symbol 0) := by
  refine ⟨reads (w:=true) (c:=true) (e:=false) (o:=global x) rfl ?_,
    reads (w:=false) (c:=false) (e:=false)
      (o:=PrimitiveHome.contents .current .symbol) rfl rfl⟩
  cases x <;> rfl

end JsProof.Test262.PrimitiveSurface
