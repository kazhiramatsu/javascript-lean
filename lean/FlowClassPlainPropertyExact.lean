import FlowClassPlainAllocation

/-! Invert the method copy and the subsequent method selection. Reads and
    writes carry their exact destination states. -/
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

theorem copy_exact {h i m t} : StringPatternBorrow.Installed h i m t ↔
    StringPatternBorrow.install h i m = some t := by
  refine ⟨?_,StringPatternBorrow.installed⟩
  rintro ⟨reads,put⟩
  rw [StringPatternBorrow.install,resolves.mpr reads]
  exact RegExpMatch.AccessFlow.assigned.mpr put

theorem selected_iff {f m h t} : StringPatternBorrow.Selected f m h t ↔
    StringPatternBorrow.select f m h = some t := by
  refine ⟨?_,StringPatternBorrow.selected⟩
  intro read
  rw [StringPatternBorrow.select,Objects.get_iff.mp read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_true (show m.owner = m.owner from rfl)]
  rfl

end JsProof.Test262.StringReplacePlain.PlainFlow
