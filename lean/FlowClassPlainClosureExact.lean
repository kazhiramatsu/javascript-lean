import FlowClassPlainAllocation

/-! Hoisting needs a truly vacant own property and an extensible global.
    The named function is instantiated before the binding is assigned. -/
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

theorem available {name}
    (ok : (TopLevel.Env.mk global []).declare (.script false) (key name) .variable =
      some (declare name .undef)) : writable name = true := by
  change (if (global.own (key name)).isNone && global.extensible
    then some (declare name .undef) else none) = some _ at ok
  cases eq : global.own (key name) with
  | some d => rw [eq] at ok; cases ok
  | none =>
    cases ext : global.extensible with
    | false => rw [eq,ext] at ok; cases ok
    | true => exact decide_eq_true ⟨eq,ext⟩

theorem started_iff {r h} : Started r h ↔ setup r = some h := by
  refine ⟨?_,started⟩
  intro premise
  cases premise with
  | datum => rfl
  | inline => rfl
  | @named name i b t fresh vacant ext _ =>
    have ok : writable name = true := decide_eq_true ⟨vacant,ext⟩
    rw [setup,ok,fresh.1]
    rfl
  | hoisted made _ =>
    rw [setup,available (made false)]
    rfl

end JsProof.Test262.StringReplacePlain.PlainFlow
