import FlowClassInheritedConstruct

/-! Lookup runs on the inherited instance. The selected method belongs
    to Array.prototype, but the callback observes the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)

open Objects.ArrayCallback (Method Request)

def methodReceiver (m : Method) : Code ObjectId :=
  .read fun h => fetch (SearchEffects.lookup h "f") fun
  | .object i =>
    (Flow.OrdinaryAccess.lookup i (key m) h.nodes.length).bind fun hit =>
    if i ≠ ArrayScripts.arrayProto ∧ brand h (.object i) = some (.normal false) ∧
       hit = some (methodSlot m) then .done i
    else .blocked "unexpected method or receiver"
  | _ => .blocked "primitive receiver"

theorem resolved (h m) : Reads h (methodReceiver m) (resolve h m) := by
  rw [methodReceiver,Reads,effect,resolve]
  apply Reads.fetch
  intro v
  cases v with
  | object i =>
    rw [Reads,sequence,Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
    dsimp only
    cases search h i (key m) h.nodes.length with
    | none =>
      rw [ite_eq_right (fun e => nomatch e.2.2)]
      rfl
    | some hit =>
      by_cases eq : i ≠ ArrayScripts.arrayProto ∧ brand h (.object i) = some (.normal false) ∧
          hit = some (methodSlot m)
      · dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
        rw [ite_eq_left eq,ite_eq_left (And.intro eq.1 ⟨eq.2.1,congrArg some eq.2.2⟩)]
        rfl
      · dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
        rw [ite_eq_right eq,ite_eq_right (fun e => eq ⟨e.1,e.2.1,Option.some.inj e.2.2⟩)]
        rfl
  | _ => rfl

theorem resolution {m h i t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (methodReceiver m) h)
      (Flow.VM.start (.done i) t) ↔ Resolves h m i ∧ t = h := by
  rw [(resolved h m).trace,resolve_iff]

def request (d : Dispatch) : Code Request :=
  (methodReceiver d.method).bind fun i =>
  (Flow.Events.compile SearchEffects.HookFlow.input d.args).bind fun args =>
    .done (arguments d.method (.object i) args)

theorem request_effect (d h) : effect (request d) h = d.request h := by
  rw [request,Dispatch.request]
  apply (resolved h d.method).then_do
  intro i
  apply receiving (SearchEffects.HookFlow.list_effect SearchEffects.HookFlow.input_effect d.args h)
  intro _ _
  rfl

end JsProof.Test262.InheritedScripts.InheritFlow
