import FlowClassStringSplitLookup

/-! A borrowed method is obtained from String.prototype before writing
    it either to the receiver or to Number.prototype. Direct invocation
    bypasses both operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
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
open Flow.StringProtocol (getV_iff)

def install (i : ObjectId) : Code Unit :=
  (get 13 splitKey).bind fun
  | .normal v => insist (decide (v = splitFn)) <|
    (Flow.OrdinaryAccess.set fire i splitKey v (.object i) 3).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed split installation"
  | _ => .blocked "failed split lookup"

theorem install_effect (i h) : effect (install i) h = (copy h i).map receipt := by
  rw [install,copy]
  apply Flow.Linear.Gate.value (get_effect 13 splitKey h)
  intro value t
  cases value with
  | normal v =>
    dsimp only
    by_cases ok : v = splitFn
    · rw [decide_eq_true ok,ite_eq_left ok]
      dsimp only [insist,ite_true]
      apply Flow.Linear.Gate.value (effect_of_implements
        (Flow.OrdinaryAccess.set_iff fires i splitKey v (.object i) 3) t)
      intro result u
      rcases result with (_|_)|_|_ <;> rfl
    rw [decide_eq_false ok,ite_eq_right ok]
    rfl
  | _ => rfl

def prepare (r : V) : Target → Code Unit
  | .direct => .done ()
  | .self => match r with
    | .object i => install i
    | _ => .blocked "cannot install on primitive"
  | .numberPrototype => install 10

theorem prepare_effect (r dest h) :
    effect (prepare r dest) h = (borrow h r dest).map receipt := by
  cases dest with
  | direct => rfl
  | self => cases r <;> first | rfl | exact install_effect ..
  | numberPrototype => exact install_effect ..

theorem copied_iff {h i t} : copy h i = some t ↔ Copied h i t := by
  refine ⟨copied,?_⟩
  rintro ⟨u,got,wrote⟩
  rw [copy,StringScripts.lookup_iff.mpr got]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left rfl,Objects.set_iff.mp wrote]
  rfl

theorem borrow_iff {r dest h t} : borrow h r dest = some t ↔ Borrow h r dest t := by
  refine ⟨borrowed,?_⟩
  intro proof
  cases proof with
  | direct => rfl
  | self installed | number installed => exact copied_iff.mpr installed

end JsProof.Test262.StringSplit.SplitFlow
