import JModelProxyUpdateSelect
import JModelProxyMutationEffects
import Test262ProxyRemoveCheck

/-! The method is resolved afresh. Distinguish an actual false reply
from a TypeError raised by lookup, call, or invariant validation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelete
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num)
open Test262.ProxyForward (inert trapId targetId handlerId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyRemove (Section Model Action Expect ops Removed accept)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {mode : Bool} {want : Expect} {xs ys : List Action}
open ProxyChange (methods)
open Objects.Proxies.Presence (keyValue)
open Objects.Deletion (enforce)
open ProxyCommit (remove erased)
open Test262.ProxyRemove (result)

theorem models (m : Model) : Models methods (ops m) := by
  have ok := ProxyChange.implements .pair links
  exact ⟨ok.own,ok.define,ok.write,ok.erase⟩

theorem enforced (t : Heap Memory) (mode want b) :
    accept mode want b = true ↔
      enforce (want.strict mode) (.normal b,t) = (want.value,t) := by
  rw [accept,decide_eq_true_iff]
  cases b <;> exact ⟨fun same => congrArg (·,t) same,fun eq => congrArg Prod.fst eq⟩

def invocation (s : Section) (k : Key) :=
  remove (ops s.model) methods 3 k s.exposed

def arrival (s : Section) (k : Key) (h : Heap Memory) (b : Bool) (t : Heap Memory) :=
  EndpointAt links (ops s.model).erase methods.erase
    (fun i => lift (fun u => Objects.Deletion.remove u i k))
    (erased (ops s.model) k) 3 s.exposed h b t

theorem reaches (b) :
    Runs machine (invocation s k) h (.normal b) t ↔ arrival s k h b t :=
  (ProxyCommit.endpoint (models s.model).erase).symm

theorem removed (b) :
    Runs machine (invocation s k) h (.normal b) t ↔ Removed s k h (.normal b,t) :=
  (ProxyCommit.remove_iff (models s.model) 3 k s.exposed).trans Test262.ProxyRemove.remove_iff

theorem counted {test : Key} {b : Bool}
    (run : Stage (erased (ops (.counted test)) k trapId handlerId targetId) h b t) :
    t = {h with extra.calls := h.extra.calls + 1} ∧
    b = Test262.Properties.same (keyValue k) (keyValue test) := by
  obtain ⟨_,⟨a,invoke,truth⟩,_⟩ := ProxyCommit.deleted.mp run
  change some (.normal (Test262.GeneratorMeta.flag
    (Test262.Properties.same (keyValue k) (keyValue test))),{h with extra.calls := h.extra.calls + 1}) =
      some (Objects.Completion.normal a,t) at invoke
  cases invoke
  exact ⟨rfl,truth.symm⟩

end JsProof.JSCert.Registered.ProxyDelete
