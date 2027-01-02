import ObjectLegacyAccessor
import FlowObjectEffect

/-!
The four legacy methods share an effect interface. Each operation may
dispatch callbacks, change the heap or leave abruptly. Users can supply
an open implementation or use the closed actions of an existing realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Objects (Heap ObjectId Key Descriptor Outcome)
open Objects.Legacy (Operations Method Action Side)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain lift atomic)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Operations S} {h t : Heap S} {out : Objects.Completion Objects.Value}

structure Parts (S Q R : Type) where
  box : Objects.Value → Code S Q R ObjectId
  key : Objects.Value → Code S Q R Key
  own : ObjectId → Key → Code S Q R (Option Descriptor)
  parent : ObjectId → Code S Q R (Option ObjectId)
  define : ObjectId → Key → Objects.Properties.Fields → Code S Q R Unit

structure Matches (sys : System (Heap S) Q R) (ops : Operations S) (p : Parts S Q R) : Prop where
  box : ∀ v, Implements sys (p.box v) (fun h => Objects.Lineage.coerce ops.realm h v)
  key : ∀ v, Implements sys (p.key v) (fun h => ops.propertyKey h v)
  own : ∀ i k, Implements sys (p.own i k) (fun h => ops.own h i k)
  parent : ∀ i, Implements sys (p.parent i) (fun h => ops.parent h i)
  define : ∀ i k fields, Implements sys (p.define i k fields) (fun h => ops.define h i k fields)

def closed (ops : Operations S) : Parts S Q R where
  box v := lift fun h => Objects.Lineage.coerce ops.realm h v
  key v := lift fun h => ops.propertyKey h v
  own i k := lift fun h => ops.own h i k
  parent i := lift fun h => ops.parent h i
  define i k fields := lift fun h => ops.define h i k fields

theorem matches_closed : Matches sys ops (closed ops) :=
  ⟨fun _ => atomic _,fun _ => atomic _,fun _ _ => atomic _,fun _ => atomic _,
    fun _ _ _ => atomic _⟩

end JsProof.JSCert.Registered.Accessors
