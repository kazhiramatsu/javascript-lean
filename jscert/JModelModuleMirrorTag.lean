import FlowModuleDeferredFile
import Test262ModuleMirror

/-!
Probing Symbol.toStringTag must not trigger evaluation. Keep the state
between own, get, set, get, delete, has and own in that order. An
abrupt probe prevents the remaining actions from running.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MirrorTag
open Test262 Test262.ModuleMirror
open ModuleDeferredComposition
open ModuleDeferred (Cell Linked)
open Flow.Effect (onSuccess)

variable {S : Type} {m : Linked S} {sys : ModuleDeferredComposition.System S}

def probes (m : Linked S) : Code S TagResult :=
  onSuccess (own m .tag) fun desc =>
  onSuccess (ModuleDeferredComposition.get m .tag) fun initial =>
  onSuccess (assign m .tag (ModuleLive.string "replacement")) fun wrote =>
  onSuccess (ModuleDeferredComposition.get m .tag) fun current =>
  onSuccess (deleteKey m .tag) fun deleted =>
  onSuccess (has m .tag) fun present =>
  onSuccess (own m .tag) fun last =>
    .done (.ok ⟨desc,initial,wrote,current,deleted,present,last⟩)

theorem probes_iff (impl : Handles sys m.body) : Models sys (probes m) (tagTests m) :=
  Models.continue (own_iff impl .tag) fun _ =>
  Models.continue (get_iff impl .tag) fun _ =>
  Models.continue (assign_iff m .tag (ModuleLive.string "replacement")) fun _ =>
  Models.continue (get_iff impl .tag) fun _ =>
  Models.continue (delete_iff impl .tag) fun _ =>
  Models.continue (has_iff impl .tag) fun _ =>
  Models.continue (own_iff impl .tag) fun _ =>
    Models.pure _

def Unforced (m : Linked S) (s : Cell S) (d : ModuleNamespace.Descriptor) :=
  Flow.Runs (guarded m.body) (probes m) s (.ok (expectedTag d)) s ∧ d.enumerable = false

theorem unforced_iff {s d} :
    Unforced m s d ↔ tagTests m s = (.ok (expectedTag d),s) ∧ d.enumerable = false := by
  rw [Unforced,probes_iff (guarded_handles m.body)]

theorem passive (m : Linked S) (s : Cell S) : Unforced m s deferredTag :=
  unforced_iff.mpr ⟨cold m s,rfl⟩

end JsProof.JSCert.Registered.MirrorTag
