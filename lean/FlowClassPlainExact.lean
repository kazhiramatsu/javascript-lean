import FlowClassPlainPrepareExact

/-! Both protocols use the shared prepared heap, including allocation
    effects. Their outputs and the callback position lists must agree. -/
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

theorem validated_iff {x h s} : Validated x h s ↔ validate x h s = some true := by
  refine ⟨?_,validated⟩
  rintro ⟨before,after,lhs,rhs,answer⟩
  have left : invoke .es2025 x h = some before := Strings.Replacement.dispatch_iff.mpr lhs
  have right : invoke .tc39_3009 x h = some after := Strings.Replacement.dispatch_iff.mpr rhs
  rw [validate,left,right]
  exact congrArg some (decide_eq_true answer)

theorem verified_iff {p} : Verified p ↔ check p = true := by
  refine ⟨?_,verified⟩
  rintro ⟨x,h,made,ok⟩
  rw [check,execute,prepared_iff.mp made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [validated_iff.mp ok]
  rfl

theorem result_iff {p} : check p = true ↔
    ∃ x h, prepare p = some (x,h) ∧ validate x h p.expected = some true := by
  rw [← verified_iff]
  exact ⟨fun ⟨x,h,m,v⟩ => ⟨x,h,prepared_iff.mp m,validated_iff.mp v⟩,
    fun ⟨x,h,m,v⟩ => ⟨x,h,prepared m,validated v⟩⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
