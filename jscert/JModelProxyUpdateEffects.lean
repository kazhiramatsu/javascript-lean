import JModelProxyMutationEffects
import JModelProxyUpdateActions

/-! Recover observable side effects independently of later assertions.
Counting records all invocations, including a rejected write. Reporting
and defining log the key before forwarding to the real target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyChange
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId)
open Test262.ProxyQuery (setterId)
open Test262.ProxyUpdate (Section Model Memory Origin Observation Action View view ops Step)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {w : View} {k : Key} {v : V}
  {o : Origin} {a : Action} {want : Observation} {xs ys : List Action}
open ProxyCommit (written report edit commit)
open Objects.Proxies.Presence (keyValue)
variable {path : Objects.Proxies.Forward.Links Memory} {r target : ObjectId} {b : Bool}

theorem counted {test : Key}
    (fired : Stage (written (ops (.count test) path) r k v trapId handlerId targetId) h b t) :
    t = {h with extra.calls := h.extra.calls + 1} ∧
    b = Test262.Properties.same (keyValue k) (keyValue test) := by
  obtain ⟨_,⟨a,invoke,truth⟩,_⟩ := ProxyCommit.fired.mp fired
  change some (.normal (Test262.GeneratorMeta.flag
    (Test262.Properties.same (keyValue k) (keyValue test))),{h with extra.calls := h.extra.calls + 1}) =
      some (Objects.Completion.normal a,t) at invoke
  cases invoke
  exact ⟨rfl,truth.symm⟩

theorem logged {p : Key} {old : V} {d : Option Descriptor}
    (fired : Stage (report (ops (.log p old) path) k trapId handlerId targetId) h d t) :
    Objects.Integrity.ordinary.own {h with extra.own := k :: h.extra.own}
      targetId k = some (.normal d,t) :=
  (ProxyCommit.reported.mp fired).2.1

theorem forwarded {p : Key} {old : V} {fields : Objects.Properties.Fields}
    (fired : Stage (edit (ops (.log p old) path) k fields setterId handlerId targetId) h b t) :
    Objects.Integrity.ordinary.define {h with extra.defined := k :: h.extra.defined}
      targetId k fields = some (.normal b,t) :=
  (ProxyCommit.edited.mp fired).2.1

theorem captured {g owner en c n}
    (found : Objects.search h target k h.nodes.length =
      some (some ⟨owner,.accessor g (some setterId) en c⟩))
    (done : Stage (commit (ops .capture path) methods n r k v target) h b t) :
    b = true ∧ t = {h with extra.seen := .object r} := by
  obtain ⟨ok,y,invoke⟩ := (ProxyCommit.applied found).mp done
  have got := (ProxyTransit.called _ setterId (.object r) [v]).mp (stage.mp invoke)
  change some (Objects.Completion.normal Objects.Value.undef,{h with extra.seen := .object r}) =
    some (.normal y,t) at got
  exact ⟨ok,(congrArg Prod.snd (Option.some.inj got)).symm⟩

end JsProof.JSCert.Registered.ProxyChange
