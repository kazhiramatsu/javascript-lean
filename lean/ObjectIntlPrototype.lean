import ObjectIntlInstance

/-!
ECMA-402 §§12.1.1 and 19.1.1. Both services require new. Ordinary
creation gets newTarget.prototype before any locale or options
initialization. Keep the Get hook abstract, including proxy receivers.
Ordinary heap lookup recovers the existing Intl construction rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Allocate
open ConstructorRealm (Ops Default protoKey choose instanceObject)

variable {S A : Type}

abbrev Lookup (S : Type) := Heap S → ObjectId → Key → Value → Option (Outcome S Value)

def allocate (lookup : Lookup S) (ops : Ops S) (fallback : Default) (target : ObjectId)
    (h : Heap S) : Option (Outcome S ObjectId) :=
  let p := Outcome.after (lookup h target protoKey (.object target)) (choose ops target fallback)
  Outcome.after p fun proto t =>
    let (id,u) := t.allocate (instanceObject proto)
    some (.normal id,u)

def ordinary (ops : Ops S) : Lookup S :=
  fun h i k self => Objects.get ops.calls h i k self ops.fuel

theorem ordinary_agrees (ops : Ops S) (fallback : Default) (i : ObjectId) (h : Heap S) :
    allocate (ordinary ops) ops fallback i h = instanceAt ops fallback i h := rfl

abbrev Initializer (S A : Type) :=
  ObjectId → List Value → Heap S → Option (Outcome S A)

def begin (service : Service) (active : ObjectId) (newTarget : Option ObjectId) (args : List Value)
    (h : Heap S) (lookup : Lookup S) (ops : Ops S) (fallback : Default) (next : Initializer S A) :=
  invoke service active newTarget .undef args h fun target _ actual t =>
    Outcome.after (allocate lookup ops fallback target t) fun id u => next id actual u

theorem abrupt {lookup : Lookup S} {h t : Heap S} {target : ObjectId} {e : Value}
    (failed : lookup h target protoKey (.object target) = some (.throwValue e,t))
    (service : Service) (active : ObjectId) (args : List Value) (ops : Ops S) (fallback : Default)
    (next : Initializer S A) :
    begin service active (some target) args h lookup ops fallback next = some (.throwValue e,t) := by
  rw [begin,invoked]
  rw [allocate,failed];rfl

theorem reject {service : Service} (required : service.requiresNew = true) (active : ObjectId)
    (args : List Value) (h : Heap S) (lookup : Lookup S) (ops : Ops S) (fallback : Default)
    (next : Initializer S A) :
    begin service active none args h lookup ops fallback next = some (.typeError,h) :=
  no_initialization service required active .undef args h A _


end JsProof.Objects.Intl.Allocate
