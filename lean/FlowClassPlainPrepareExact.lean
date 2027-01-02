import FlowClassPlainReceiverExact
import FlowClassPlainClosureExact

/-! No receiver or callback may change between the language-order
    evaluation of the reference, search argument and replacement. -/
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

theorem supplied_iff {h r v t} : Supplied h r v t ↔ offer h r = some (v,t) := by
  refine ⟨?_,supplied⟩
  intro input
  cases input with
  | datum => rfl
  | inline ok =>
    rw [offer,ok.1]
  | named read nodeOk =>
    rw [offer]
    dsimp only
    rw [checked.mpr read,decide_eq_true nodeOk]
    rfl
  | hoisted read =>
    rw [offer,checked.mpr read]
    rfl

theorem prepared_iff {p x b} : Prepared p x b ↔ prepare p = some (x,b) := by
  refine ⟨?_,prepared⟩
  rintro ⟨h,f,t,u,a,setupOk,recv,selected,search,value,self⟩
  rw [prepare,started_iff.mp setupOk]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [receive_iff.mp recv]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [selected_iff.mp selected]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [queried_iff.mp search,supplied_iff.mp value,← self]
  rfl

end JsProof.Test262.StringReplacePlain.PlainFlow
