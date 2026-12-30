import Test262PromiseDictionaryCallbacksRun
import Test262Reflexivity

/-!
The callback observations, invocation order and exactly-once aggregate emission are bound to one complete Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryCallbacks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionaryLedger (begin run)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases init : prepare p with
  | none => rw [init] at ok; cases ok
  | some s =>
    rw [init,Option.any_some] at ok
    cases executed : run p.op (begin s.heap) (s.events ++ [.close]) with
    | none => rw [executed] at ok; cases ok
    | some pair =>
      obtain ⟨rs,t⟩ := pair
      rw [executed,Option.any_some] at ok
      change check p s rs t = true at ok
      cases final : rs.getLast? with
      | none => rw [check,final] at ok; cases ok
      | some last =>
        cases last with
        | silent | reject _ => rw [check,final] at ok; cases ok
        | resolve id =>
          rw [check,final,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
          obtain ⟨⟨⟨before,passed⟩,events⟩,result⟩ := ok
          have eq : rs = signals s id := of_decide_eq_true events
          subst rs
          have schedule := PromiseDictionaryLedger.played_iff.mp executed
          obtain ⟨u,valid,action⟩ := lastStep (PromiseDictionaryLedger.begin_valid s.heap) schedule
          obtain ⟨_,_,closed,slots,object⟩ := action.finished valid
          obtain ⟨checks,counts⟩ := callback (of_decide_eq_true result)
          exact ⟨s,id,t,before,init,passed,schedule,action.valid valid,schedule.keys,
            ⟨closed,slots⟩,object,checks,counts⟩
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.PromiseDictionaryCallbacks
