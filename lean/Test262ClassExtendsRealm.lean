import Test262ClassExtendsRead
import Test262ClassOverrideShadow
import ObjectDelete

/-!
Function allocation, wrapping and prototype descriptors. Identities for
the callable, wrapped target and accessor are independent. Generator
functions have own prototype data even though they cannot be constructed.
Only the portions of function prototypes visible to these tests are modeled.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ObjectBox (Brand)

def makeFunction (h : World) (k : ClassDefinition.Kind) : ObjectId × World :=
  if k = .generator ∨ k = .asyncGenerator then
    let (p,t) := h.allocate {prototype := some Brand.ordinary.prototype}
    t.allocate ((ObjectBox.functionObject 0).put (key "prototype")
      (.data (.object p) true false false))
  else h.allocate (ObjectBox.functionObject 0)

def bindTarget (h : World) (id : ObjectId) : Option (ObjectId × World) := do
  let o ← h.node id
  return h.allocate {(ObjectBox.functionObject 0) with prototype := o.prototype}

def boundPlain (h : World) : Option (ObjectId × ObjectId × World) := do
  let (.object original,t) := ObjectBox.generated h .undef | none
  let (bound,w) ← bindTarget t original
  return (original,bound,w)

structure Fn where
  self : ObjectId
  base : ObjectId
  heap : World

def Subject.make (h : World) : Subject → Option Fn
  | .direct k =>
    let (fn,t) := makeFunction h k
    some ⟨fn,fn,t⟩
  | .bound k => do
    let (fn,t) := makeFunction h k
    let (id,u) ← bindTarget t fn
    return ⟨id,fn,u⟩
  | .proxy k =>
    let (fn,t) := makeFunction h k
    let (id,u) := t.allocate {prototype := some Brand.function.prototype}
    some ⟨id,fn,u⟩
  | .boundPlain => do
    let (fn,id,u) ← ClassExtends.boundPlain h
    return ⟨id,fn,u⟩
  | .builtinProxy =>
    let (id,t) := h.allocate (ObjectBox.functionObject 2)
    some ⟨id,id,t⟩

def accessor (h : World) (id fn : ObjectId) (setter configurable : Bool) : Option World := do
  let tag := if setter then "set" else "get"
  let flags := if configurable then [(key "configurable",flag true)] else []
  let (descriptor,t) := ObjectBox.literalObject h ((key tag,.object fn)::flags)
  let (.normal (.object result),w) ← Properties.defineProperty .object
    ClassOverride.descriptorHooks t t.nodes.length (.object id) (key "prototype") descriptor | none
  guard (decide (id = result))
  return w

def poisonAccessor (f : Fn) (setter : Bool) : Option World := do
  let (.object fn,t) := ObjectBox.generated f.heap .undef | none
  accessor t f.self fn setter false

def Poison.prepare (f : Fn) : Poison → Option World
  | .absent => some f.heap
  | .getter _ => poisonAccessor f false
  | .setter _ => poisonAccessor f true
  | .trap _ => do
    let (.object fn,t) := ObjectBox.generated f.heap .undef | none
    return (ObjectBox.literalObject t [(key "get",.object fn)]).2

def ordinaryGet (call : Objects.Calls State) (h : World) (id : ObjectId) :=
  get call h id (key "prototype") (.object id) h.nodes.length

def Rejection.read (r : Rejection) (f : Fn) : ClassDefinition.Reader State := fun h id =>
  match r.poison with
  | .getter msg | .setter msg => ordinaryGet (ClassOverride.poison msg) h id
  | .trap _ => none -- Unreachable in this grammar by no_get.
  | .absent =>
    match r.subject with
    | .proxy _ => get plain.calls h f.base (key "prototype") (.object id) h.nodes.length
    | _ => ordinaryGet plain.calls h id

def Rejection.ops (r : Rejection) (f : Fn) : Heritage State :=
  r.subject.callable.ops f.self Brand.function.prototype (r.read f)

def Expected.accepts (out : Objects.Completion Parent) : Expected → Bool
  | .type => match out with | .typeError => true | _ => false
  | .test => false

def Expected.caught (e : Expected) (out : Objects.Completion Parent) :=
  e = .type ∧ out = .typeError

theorem catches_iff {e : Expected} {out : Objects.Completion Parent} :
    e.accepts out = true ↔ e.caught out := by
  cases e with
  | type =>
    cases out with
    | typeError => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
    | _ => exact ⟨fun bad => (by cases bad),fun h => (by cases h.2)⟩
  | test => exact ⟨fun bad => (by cases bad),fun h => (by cases h.1)⟩
end JsProof.Test262.ClassExtends
