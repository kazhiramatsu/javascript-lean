import FlowClassPlainSetup

/-! Use the same canonical binding in Script mode for every replacement
    form. Function expressions remain unevaluated until their argument turn. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

theorem start_iff {r h} : Runs machine (startPlan r) initial () h ↔ Started r h := by
  rw [started_iff]
  cases r with
  | named name b =>
    rw [startPlan,Flow.Runs.bind_iff,setup]
    constructor
    · rintro ⟨⟨⟩,_,valid,next⟩
      obtain ⟨free,rfl⟩ := (Confirms.test ..).run.mp valid
      obtain ⟨i,t,made,set⟩ := Flow.Runs.bind_iff.mp next
      rw [free,(make_iff.mp made).1,(registered made free).mp set]
      rfl
    intro ready
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ready
    have free := GeneratorMeta.guarded hit
    cases done
    have made := make_iff.mpr (allocated initial name)
    exact ⟨(),initial,(Confirms.test ..).run.mpr ⟨free,rfl⟩,
      .bind made ((registered made free).mpr rfl)⟩
  | hoisted name => exact reserved
  | datum | inline =>
    constructor
    · intro ran; cases ran; rfl
    intro eq; cases eq; exact .done

end JsProof.Test262.StringReplacePlain.PlainFlow
