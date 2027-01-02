import FlowClassStringSplitLookup
import Test262StringCalls

/-! Ordinary Get retains the base as receiver. A borrowed method must
    be fetched before assignment to the destination object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.CallFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open ArgumentFlow (args_effect)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

theorem fetch_effect (r) (m : Method) (h) : effect (load r m.key) h = lookup h r m :=
  StringSplit.SplitFlow.load_effect r m.key h

theorem lookup_iff {h r m t} :
    lookup h r m = some (.normal m.value,t) ↔ Lookup h m r t := by
  refine ⟨looked,?_⟩
  intro ok
  cases ok with
  | object seen => exact Objects.get_iff.mp seen
  | primitive box seen =>
    cases r with
    | object => cases box
    | symbol | primitive =>
      dsimp only [lookup]
      rw [box]
      exact Objects.get_iff.mp seen

def transfer (target : Target) (m : Method) : Code Unit := .read fun h =>
  fetch (target.base h) fun i =>
  (load (.object origin) m.key).bind fun
  | .normal v => insist (decide (v = m.value)) <|
    (Flow.OrdinaryAccess.set fire i m.key v (.object i) 3).bind fun
    | .normal true => .done ()
    | _ => .blocked "method assignment failed"
  | _ => .blocked "method lookup failed"

theorem transfer_effect (dest m h) :
    effect (transfer dest m) h = (borrow h dest m).map receipt := by
  rw [transfer,effect,borrow]
  apply found
  intro i
  apply Flow.Linear.Gate.value (fetch_effect (.object origin) m h)
  intro value t
  cases value with
  | normal v =>
    dsimp only
    by_cases ok : v = m.value
    · rw [decide_eq_true ok,ite_eq_left ok]
      dsimp only [insist,ite_true]
      apply Flow.Linear.Gate.value (effect_of_implements
        (Flow.OrdinaryAccess.set_iff fires i m.key v (.object i) 3) t)
      intro result u
      rcases result with (_|_)|_|_ <;> rfl
    rw [decide_eq_false ok,ite_eq_right ok]
    rfl
  | _ => rfl

theorem borrow_iff {h dest m t} : borrow h dest m = some t ↔ Borrow h dest m t := by
  refine ⟨borrowed,?_⟩
  rintro ⟨i,u,base,read,wrote⟩
  rw [borrow,base]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [lookup_iff.mpr (.object read)]
  dsimp only [Option.bind_some]
  rw [ite_eq_left rfl,Objects.set_iff.mp wrote]
  rfl

end JsProof.Test262.StringCalls.CallFlow
