import FlowClassStringSplitConvert

/-! Resolve the method before the protocol gate. Convert the subject
    on the resulting heap, then compute fields without further writes. -/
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

def invoke (r : V) (sep : Separator) (d : Datum) : Code (List Text) :=
  (load r splitKey).bind fun
  | .normal f => insist (decide (f = splitFn)) <|
    (setup r sep d).bind fun _ =>
      (asText r).bind fun
      | .normal s => collect s sep d
      | _ => .blocked "abrupt split subject conversion"
  | _ => .blocked "missing split method"

theorem invoke_effect (r sep d h) :
    effect (invoke r sep d) h = StringSplit.apply h r sep d := by
  rw [invoke,StringSplit.apply]
  apply receiving (load_effect r splitKey h)
  intro method t
  cases method with
  | normal f =>
    dsimp only
    by_cases same : f = splitFn
    · rw [decide_eq_true same,ite_eq_left same]
      dsimp only [insist,ite_true]
      apply Flow.Linear.Gate.changed (setup_effect r sep d t)
      intro u
      apply receiving (asText_effect r u)
      intro subject w
      cases subject with
      | normal s =>
        rw [collect_effect]
        dsimp only
        cases fields s sep d <;> rfl
      | _ => rfl
    rw [decide_eq_false same,ite_eq_right same]
    rfl
  | _ => rfl

theorem applied_iff {h r sep d xs w} :
    StringSplit.apply h r sep d = some (xs,w) ↔ Applied h r sep d xs w := by
  refine ⟨applied,?_⟩
  rintro ⟨t,u,s,_,target,passed,converted,_,cuts⟩
  have text : Strings.toText StringCalls.ops u r = some (.normal s,w) :=
    Strings.coerce_iff.mpr converted
  rw [StringSplit.apply,lookup_iff.mpr target]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left rfl,gate_iff.mpr passed]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [text]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fields_iff.mpr cuts]
  rfl

theorem invoke_iff {r sep d h xs w} :
    Flow.Runs machine (invoke r sep d) h xs w ↔ Applied h r sep d xs w := by
  rw [Flow.Linear.runs_iff,invoke_effect,applied_iff]

end JsProof.Test262.StringSplit.SplitFlow
