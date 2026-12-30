import ObjectIntlChoiceResolve
import Test262IntlConstructionRealm

/-!
Resolve Intl and its constructor in the projected realm. Ordinary
instance creation is separate from option processing. The prototype
supplies resolvedOptions and the fresh instance has the service brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlChoice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options.Choice (Target Initialized Resolved remember)
open IntlConstruction (proto ctor objectProto functionProto initial classPrototype
  bound Selected selected access read reads ops)
open ConstructorRealm (instanceObject)
open GeneratorMeta (fn)

def methodName := "resolvedOptions"
def methodId := 11
def parent (k : Target) :=
  (classPrototype k.owner).put (key methodName) (.data (.object methodId) true false true)

def realm (k : Target) : Store :=
  (((initial k.owner).setNode proto (parent k)).allocate (fn functionProto methodName 0)).2

def attached (k : Target) := (realm k).allocate (instanceObject proto)

def methodEntry (k : Target) : Properties.Method :=
  ⟨["Intl",k.owner.name,"prototype"],methodName,methodName,0⟩

theorem registered (k : Target) : methodEntry k ∈ IntlAPI.methods k.owner.name := by
  cases k <;> exact .tail _ (.head _)

structure Ready (k : Target) : Prop where
  service : Selected k.owner (realm k)
  constructed : Intl.instanceAt (ops (realm k)) (fun _ => proto) ctor (realm k) =
    some (.normal (attached k).1,(attached k).2)
  fresh : (realm k).node (attached k).1 = none
  built : (attached k).2.node (attached k).1 = some (instanceObject proto)
  method : methodEntry k ∈ IntlAPI.methods k.owner.name
  inherited : access (attached k).2 (attached k).1 (key methodName) (.object methodId)
  object : (attached k).2.node methodId = some (fn functionProto methodName 0)

theorem ready {k : Target} (ok : bound k.owner (realm k) = true) : Ready k := by
  have picked := selected ok
  refine ⟨picked,?_,Heap.allocate_fresh _ (instanceObject proto),
    Heap.node_allocate _ _,registered k,?_,?_⟩
  · have slot : Get (ops (realm k)).calls (realm k) ctor ConstructorRealm.protoKey (.object ctor)
        (ops (realm k)).fuel (.normal (.object proto),realm k) := picked.prototype
    have result := ConstructorRealm.own_object (fallback:=fun _ => proto) slot
    rw [Intl.instanceAt,result]
    rfl
  · exact ⟨some ⟨proto,.data (.object methodId) true false true⟩,
      .parent (o:=instanceObject proto) (Heap.node_allocate _ _) rfl rfl
        (.own (o:=parent k) rfl (Object.own_put ..)),.data⟩
  · rfl

def result (k : Target) (answer : Text) :=
  ∀ (brands : Intl.Slots) (slots : Intl.Options.Choice.Slots),
    Resolved k (Intl.register brands (attached k).1 k.owner)
      (remember slots (attached k).1 k answer) (attached k).1 objectProto (attached k).2 answer

theorem returned (k : Target) (answer : Text) : result k answer :=
  fun brands slots => Intl.Options.Choice.finished _ _ _ _ _ _ slots (Intl.initialized_here brands _ _)

end JsProof.Test262.IntlChoice
