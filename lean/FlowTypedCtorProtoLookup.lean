import FlowClassOrdinaryGet
import ObjectConstructorRealm

/-! GetPrototypeFromConstructor as a compositional heap plan. Consult the
constructor's realm only when the prototype read returns a non-object.
A getter may throw or change the heap before the next operation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConstructorLookup
open Objects (Heap ObjectId)
open Objects.ConstructorRealm (Ops Realm Default protoKey)
open ObjectEffect (Code)
open OrdinaryAccess (Dispatcher Dispatches)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {op : Ops S} {fire : Dispatcher S Q R}

def defaultProto (home : ObjectId → Option Realm) (id : ObjectId) (fallback : Default) :
    Code S Q R ObjectId :=
  match home id with
  | none => .blocked "missing constructor realm"
  | some r => .done (.normal (fallback r))

def select (home : ObjectId → Option Realm) (id : ObjectId) (fallback : Default) :
    Objects.Value → Code S Q R ObjectId
  | .object p => .done (.normal p)
  | .primitive _ | .symbol _ => defaultProto home id fallback

theorem select_iff (id : ObjectId) (fallback : Default) (v : Objects.Value) :
    Implements sys (select op.realm id fallback v)
      (Objects.ConstructorRealm.choose op id fallback v) := by
  cases v with
  | object => exact Implements.done _
  | primitive | symbol =>
    rw [select,defaultProto]
    intro h out t
    rw [Objects.ConstructorRealm.choose]
    cases op.realm id with
    | none => exact Implements.blocked _
    | some => exact Implements.done _

def read (fire : Dispatcher S Q R) (op : Ops S) (id : ObjectId) (fallback : Default) :
    Code S Q R ObjectId :=
  ObjectEffect.next (OrdinaryAccess.get fire id protoKey (.object id) op.fuel)
    (select op.realm id fallback)

theorem read_iff (bridge : Dispatches sys fire op.calls) (id : ObjectId) (fallback : Default) :
    Implements sys (read fire op id fallback) (Objects.ConstructorRealm.read op id fallback) :=
  ObjectEffect.chain (OrdinaryAccess.get_iff bridge _ _ _ _) (select_iff id fallback)

theorem direct {e : Expansion (Heap S) Q R} (bridge : Dispatches (plain e) fire op.calls)
    {id : ObjectId} {fallback : Default} {h t : Heap S} {out : Objects.Completion ObjectId} :
    VM.Trace e (VM.start (read fire op id fallback) h) (VM.start (.done out) t) ↔
      Objects.ConstructorRealm.Read op id fallback h (out,t) :=
  VM.execution_iff.trans ((read_iff bridge id fallback).trans Objects.ConstructorRealm.read_iff)

end JsProof.Flow.ConstructorLookup
