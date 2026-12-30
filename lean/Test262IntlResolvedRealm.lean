import ObjectIntlResolved
import Test262IntlConstructionRealm

/-!
The resolution method is inherited from the selected service's
prototype. The function slot is linked to the common method registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (ctor proto functionProto initial classPrototype calls access ops
  bound Selected selected)
open ConstructorRealm (instanceObject)
open GeneratorMeta (fn)

def method := 11
def parent := (classPrototype .display).put (key "resolvedOptions")
  (.data (.object method) true false true)
def realm : Store :=
  (((initial .display).setNode proto parent).allocate (fn functionProto "resolvedOptions" 0)).2
def made := realm.allocate (instanceObject proto)
def metadata : Properties.Method :=
  ⟨["Intl","DisplayNames","prototype"],"resolvedOptions","resolvedOptions",0⟩

structure Receiver : Prop where
  lookup : Selected .display realm
  constructed : Intl.instanceAt (ops realm) (fun _ => proto) ctor realm =
    some (.normal made.1,made.2)
  fresh : realm.node made.1 = none
  parent : made.2.node made.1 = some (instanceObject proto)
  registered : metadata ∈ IntlAPI.methods "DisplayNames"
  inherited : access made.2 made.1 (key "resolvedOptions") (.object method)
  callable : made.2.node method = some (fn functionProto "resolvedOptions" 0)

theorem receiver : Receiver := by
  have picked : Selected .display realm := by
    refine ⟨IntlConstruction.registered _,?_,?_,?_⟩
    · exact ⟨some ⟨IntlConstruction.global,.data (.object IntlConstruction.root) true false true⟩,
        .own rfl rfl,.data⟩
    · exact ⟨some ⟨IntlConstruction.root,.data (.object ctor) true false true⟩,.own rfl rfl,.data⟩
    · exact ⟨some ⟨ctor,.data (.object proto) false false false⟩,.own rfl rfl,.data⟩
  refine ⟨picked,?_,Heap.allocate_fresh _ (instanceObject proto),
    Heap.node_allocate _ _,.tail _ (.head _),?_,rfl⟩
  · have slot : Get (ops realm).calls realm ctor ConstructorRealm.protoKey (.object ctor)
        (ops realm).fuel (.normal (.object proto),realm) := picked.prototype
    have result := ConstructorRealm.own_object (fallback:=fun _ => proto) slot
    rw [Intl.instanceAt,result]
    rfl
  · exact ⟨some ⟨proto,.data (.object method) true false true⟩,
      .parent (o:=instanceObject proto) (Heap.node_allocate _ _) rfl rfl
        (.own (o:=parent) rfl (Object.own_put ..)),.data⟩

end JsProof.Test262.IntlResolved
