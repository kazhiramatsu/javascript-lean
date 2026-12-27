import Test262ErrorFamilySyntax
import Test262GeneratorMetaGraph

/-!
Intrinsic graph for §§20.5.1–6. Search is positive only on the sparse
built-ins. Roles carry the internal slots, including [[ErrorData]],
independently of the visible name, prototype and message.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (hidden link fn)

def objectProto := 0
def functionProto := 1
def functionCtor := 2

def Family.ctor : Family → ObjectId
  | .error => 3
  | .eval => 5
  | .range => 7
  | .reference => 9
  | .syntaxError => 11
  | .typeError => 13
  | .uri => 15

def Family.proto (f : Family) : ObjectId := f.ctor + 1

def Family.ctorParent : Family → ObjectId
  | .error => functionProto
  | _ => Family.error.ctor

def Family.protoParent : Family → ObjectId
  | .error => objectProto
  | _ => Family.error.proto

def Family.constructorObject (f : Family) :=
  fn f.ctorParent f.name 1 [link f.proto false]

def Family.prototypeObject (f : Family) : Object :=
  {prototype := some f.protoParent, properties := [
    hidden "constructor" (.object f.ctor) true,
    hidden "message" (str "") true, hidden "name" (str f.name) true]}

def initial : Store :=
  { extra := ()
    nodes := [
      {},
      fn objectProto "" 0 [hidden "constructor" (.object functionCtor) true],
      fn functionProto "Function" 1 [link functionProto false],
      Family.error.constructorObject,Family.error.prototypeObject,
      Family.eval.constructorObject,Family.eval.prototypeObject,
      Family.range.constructorObject,Family.range.prototypeObject,
      Family.reference.constructorObject,Family.reference.prototypeObject,
      Family.syntaxError.constructorObject,Family.syntaxError.prototypeObject,
      Family.typeError.constructorObject,Family.typeError.prototypeObject,
      Family.uri.constructorObject,Family.uri.prototypeObject ] }

inductive Role where
  | prototype | functionProto | functionCtor
  | base (f : Family)
  | derived (f : Family)
  | childProto
  | instanceData
  deriving Repr

def Role.callable : Role → Bool
  | .functionProto | .functionCtor | .base _ | .derived _ => true
  | _ => false

def Role.constructible : Role → Bool
  | .functionCtor | .base _ | .derived _ => true
  | _ => false

def Role.hasData : Role → Bool
  | .instanceData => true
  | _ => false

def initialRole : ObjectId → Role
  | 1 => .functionProto
  | 2 => .functionCtor
  | 3 => .base .error
  | 5 => .base .eval
  | 7 => .base .range
  | 9 => .base .reference
  | 11 => .base .syntaxError
  | 13 => .base .typeError
  | 15 => .base .uri
  | _ => .prototype

def resolveRole (i : ObjectId) : List (ObjectId × Role) → Role
  | [] => initialRole i
  | (j,r)::tail => if i = j then r else resolveRole i tail

structure World where
  helpers : Helpers
  heap : Store := initial
  slots : List (ObjectId × Role) := []
  vars : GeneratorMeta.Env := []
  deriving Repr

def World.role (h : World) (i : ObjectId) := resolveRole i h.slots

def World.read (h : World) (x : String) : Option V := do
  if let some f := Family.read x then return .object f.ctor
  if x = "Function" then return .object functionCtor
  GeneratorMeta.resolve x h.vars

def World.bind (h : World) (x : String) (v : V) : Option World := do
  guard (h.read x).isNone
  return {h with vars := (x,v)::h.vars}

def World.data (h : World) (i : ObjectId) (k : Key) :=
  GeneratorMeta.World.data { helpers := h.helpers, heap := h.heap } i k

theorem data_get {h : World} {i k v} (hit : h.data i k = some v) (call : Calls Unit) :
    Get call h.heap i k (.object i) 12 (.normal v,h.heap) :=
  GeneratorMeta.data_get (h := { helpers := h.helpers,heap := h.heap }) hit call

def World.fresh (h : World) (r : Role) (o : Object) : ObjectId × World :=
  let (i,t) := h.heap.allocate o
  (i,{h with heap := t,slots := (i,r)::h.slots})

def World.proto (h : World) (i : ObjectId) : Option ObjectId := do
  let .object p ← h.data i (key "prototype") | none
  return p

def childObject (p c : ObjectId) : Object :=
  { prototype := some p, properties := [hidden "constructor" (.object c) true] }

def World.subclass (h : World) (name : String) (base : Family) (p : ObjectId) :
    ObjectId × World :=
  let (i,t) := h.fresh .childProto (childObject p (h.heap.nodes.length + 1))
  t.fresh (.derived base) (fn base.ctor name 0 [link i false])

def World.extend (h : World) (x : String) (base : Family) : Option World := do
  let p ← h.proto base.ctor
  let (i,t) := h.subclass x base p
  t.bind x (.object i)

def World.customize (h : World) (x : String) (v : Text) : Option World := do
  let .object i ← h.read x | none
  let .derived _ := h.role i | none
  let p ← h.proto i
  let .childProto := h.role p | none
  let (.normal true,t) ← Objects.set GeneratorMeta.poisonCall h.heap p (key "message")
    (.primitive (.text v)) (.object p) 12 | none
  return {h with heap := t}
end JsProof.Test262.ErrorFamily
