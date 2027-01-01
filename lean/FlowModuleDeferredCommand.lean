import FlowModuleDeferredWrite
import Test262ModuleDeferredProof

/-!
Compile the root's intervening operation. The private-field branch
uses the separate nonextensible-applies-to-private proposal, with
the feature checked at the file boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleDeferred (Probe Operation Dependency Log keyPart numeric after)

variable {S : Type} {sys : System S} {m : Linked S}

def probe (owner : String) : Probe → Code S Unit
  | .prototype => discard (.done (.ok (ModuleNamespace.prototype owner)))
  | .extensible => discard (.done (.ok (ModuleNamespace.extensible owner)))
  | .prevent => enforce (.done (.ok (ModuleNamespace.preventExtensions owner)))
  | .changeProto =>
    match ModuleNamespace.setPrototype owner false true, ModuleNamespace.setPrototype owner false false with
    | some (.ok _),some (.ok _) => .done (.ok ())
    | _,_ => .done (.error .test)
  | .privateField =>
    match ModuleDeferred.addPrivate (ModuleNamespace.extensible owner) false with
    | .error .typeError => .done (.ok ())
    | _ => .done (.error .test)

def operation (m : Linked S) (owner : String) : Operation → Code S Unit
  | .reflect q => probe owner q
  | .ownKeys part =>
    onSuccess (keys m) fun names => discard (.done (.ok (keyPart part names)))
  | .read _ k => discard (get m k)
  | .contains _ k => discard (has m k)
  | .descriptor k => discard (own m k)
  | .remove k => caught (enforce (deleteKey m k))
  | .assign k text => caught (enforce (assign m k (.scalar (.text text))))
  | .define k text => caught (enforce (defineOwn m k {value := some (.scalar (.text text))}))
  | .field k n => caught (enforce (createData m k (numeric n)))
  | .superSet k n => caught (enforce (receiverSet m k (numeric n)))

theorem probe_iff (owner q) : Models sys (probe owner q) (ModuleDeferred.reflectOp owner q) := by
  cases q <;> exact Models.pure ()

theorem operation_iff (impl : Handles sys m.body) (owner op) :
    Models sys (operation m owner op) (ModuleDeferred.execute m owner op) := by
  cases op with
  | reflect => exact probe_iff _ _
  | ownKeys => exact Models.continue (keys_iff impl) fun _ => Models.pure ()
  | read => exact Models.discard (get_iff impl _)
  | contains => exact Models.discard (has_iff impl _)
  | descriptor => exact Models.discard (own_iff impl _)
  | remove => exact Models.caught (Models.enforce (delete_iff impl _))
  | assign => exact Models.caught (Models.enforce (assign_iff _ _ _))
  | define => exact Models.caught (Models.enforce (define_iff impl _ _))
  | field => exact Models.caught (Models.enforce (create_iff impl _ _))
  | superSet => exact Models.caught (Models.enforce (receiver_iff impl _ _))

theorem operation_rule {sys : System Log} {d : Dependency} (impl : Handles sys d.linked.body)
    (owner op log) : Runs sys (operation d.linked owner op) ⟨log,none⟩ (.ok ())
      (after d op.triggers log) :=
  (operation_iff impl _ _).mpr (ModuleDeferred.operation_rule d owner op log)

theorem cache_guarded (d : Dependency) (owner op log) :
    Runs (guarded d.linked.body) (operation d.linked owner op) ⟨log,none⟩
      (.ok ()) (after d op.triggers log) :=
  operation_rule (guarded_handles _) _ _ _

end JsProof.Test262.ModuleDeferredComposition
