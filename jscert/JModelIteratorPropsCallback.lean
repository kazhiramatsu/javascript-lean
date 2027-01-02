import JModelIteratorPropsDiscover
import JModelIteratorPropertyAccess
import JModelIteratorDispose

/-!
Create the callback receiver, initialize its two observation cells and assign the fresh function to return. Once lookup identifies that function, disposal calls it with an empty argument vector.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorProps (Callback)
open IteratorProps.Disposal (ops methodBody dummy)
open IteratorTrace (setLocal localValue)
open Assignment.Closing (returnKey)
open IteratorProperty (assign assign_eq)
open IteratorReturn (dispose dispose_eq)

def setup (c : Callback) : Code Memory (ObjectId × ObjectId) :=
  (emit fun h => h.allocate {prototype := some iterProto}).bind fun i =>
    (Flow.Linear.modify fun h => setLocal h "returnCalled" true (flag c.called)).bind fun _ =>
      (Flow.Linear.modify fun h =>
        setLocal h "argumentCount" true (.primitive (.number c.count))).bind fun _ =>
        (emit fun h => h.allocate IteratorShape.ordinaryFunction).bind fun fn =>
          (assign (IteratorStream.call IteratorShape.ordinary) i returnKey (.object fn)).bind fun
            | .normal true => .done (i,fn)
            | _ => .blocked "return assignment"

theorem setup_eq (c : Callback) (h : Memory) :
    effect (setup c) h =
      (IteratorProps.Disposal.setup c h).map (fun r => ((r.1,r.2.1),r.2.2)) := by
  rw [setup,Flow.Linear.sequence,emit_effect,IteratorProps.Disposal.setup]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,Flow.Linear.modify_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,Flow.Linear.modify_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,assign_eq]
  generalize Objects.set _ _ _ _ _ _ _ = call
  cases call with
  | none => rfl
  | some pair =>
    obtain ⟨status,t⟩ := pair
    cases status with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem called_once {h t : Memory} {i fn : ObjectId} {done : Bool} {v : V}
    (lookup : Get (ops fn done).call h i returnKey (.object i)
      h.nodes.length (.normal (.object fn),h))
    (trace : Ends (dispose (ops fn done) i) h (.normal v) t) :
    v = .undef ∧ t = (methodBody done [] h).2 ∧
    localValue t "argumentCount" = some (ArrayCallback.indexValue 0) ∧
    localValue t "returnCalled" = some (flag true) := by
  obtain ⟨called,fields⟩ := IteratorProps.Disposal.called_once lookup
  rw [relation,Flow.Linear.runs_iff,dispose_eq,called] at trace
  cases trace
  exact ⟨rfl,rfl,fields⟩

end JsProof.JSCert.Registered.IteratorClients
