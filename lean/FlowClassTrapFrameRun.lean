import FlowClassTrapFrameBody
import FlowClassTrapFrameCheck

/-! Publish the body heap on return and validate on that post-state.
    The event identifies the handler, target and actual arguments at entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

abbrev Answer := V × List Event

def pack (out : ResultState) : Answer × StoreState := ((out.1,out.2.1),out.2.2)

def invokeTrap (trap : Trap) (op : Operation) : Code Answer :=
  .read fun h => insist (supports ⟨trap,h⟩ op) <|
  (frame trap op).bind fun f =>
  (isolate f (body trap.work)).bind fun result =>
  .write result.2.store <|
  (returning result.2 trap.exit).bind fun reply =>
  (validate op reply).bind fun v =>
  .done (v,op.called h :: result.1)

theorem invoke_effect (trap op s) :
    effect (invokeTrap trap op) s = (invoke ⟨trap,s⟩ op).map pack := by
  rw [invokeTrap,effect,invoke]
  cases supports ⟨trap,s⟩ op with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl]
    change effect _ s =
      ((op.frame ⟨trap,s⟩ >>= fun f => do
        let (es,g) ← perform f trap.work
        let (reply,t) ← leave g trap.exit
        let (v,r) ← finish t op reply
        return (v,op.called s :: es,r))).map pack
    apply Flow.Linear.Framed.then_map (frame_effect trap op s)
    intro f
    rw [sequence,Flow.Linear.isolate_eq,body_effect]
    cases perform f trap.work with
    | none => rfl
    | some xs =>
      obtain ⟨es,g⟩ := xs
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [effect,sequence,returning_effect]
      cases leave g trap.exit with
      | none => rfl
      | some p =>
        obtain ⟨reply,t⟩ := p
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,validate_effect]
        cases finish t op reply <;> rfl

theorem invoked_iff {trap op s v es t} :
    Flow.Runs machine (invokeTrap trap op) s (v,es) t ↔
      Invoked ⟨trap,s⟩ op (v,es,t) := by
  rw [Flow.Linear.runs_iff,invoke_effect,← invoke_iff]
  cases invoke ⟨trap,s⟩ op with
  | none => constructor <;> intro no <;> cases no
  | some p =>
    obtain ⟨a,xs,r⟩ := p
    constructor <;> intro ok <;> cases ok <;> rfl

end JsProof.Test262.ProxyCall.TrapFlow
