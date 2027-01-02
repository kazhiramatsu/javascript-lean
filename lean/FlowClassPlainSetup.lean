import FlowClassPlainFunction

/-! Function declarations install a new ordinary data property. Var
    declarations reserve the uninitialized name with value undefined. -/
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

def startPlan : Replacement → Code Unit
  | .named name _ =>
    (expectTrue (writable name)).bind fun _ =>
      (make name).bind fun i => Flow.ScriptCell.defineFunction globalId (key name) i
  | .hoisted name => Flow.ScriptCell.reserve globalId (key name)
  | _ => .done ()

theorem registered {name h i t} (created : Runs machine (make name) initial i h)
    (free : writable name = true) :
    Runs machine (Flow.ScriptCell.defineFunction globalId (key name) i) h () t ↔
      t = h.setNode globalId (declare name (.object i)).target := by
  have current := global_after created
  obtain ⟨missing,ext⟩ := writable_slot free
  have valid : Properties.define global (key name) (.full (TopLevel.varProperty (.object i))) =
      some (declare name (.object i)).target := by
    rw [Properties.define,missing,ext]
    change some (Properties.install global (key name) (TopLevel.varProperty (.object i))) = _
    rw [Properties.install,missing,ite_eq_right (fun no => nomatch no)]
    rfl
  rw [Flow.ScriptCell.defined]
  constructor
  · rintro ⟨o,u,live,_,_,put,rfl⟩
    rw [current] at live
    cases live
    have eq := Option.some.inj ((Properties.define_iff.mpr put).symm.trans valid)
    rw [eq]
  intro eq
  exact ⟨global,_,current,missing,ext,Properties.define_iff.mp valid,eq⟩

theorem reserved {name t} : Runs machine (Flow.ScriptCell.reserve globalId (key name)) initial () t ↔
    setup (.hoisted name) = some t := by
  rw [Flow.ScriptCell.reserve_iff,GlobalVar.introduce,initial_global,setup]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  have gate : ((global.own (key name)).isNone && global.extensible) = writable name := by
    change _ = decide (global.own (key name) = none ∧ global.extensible = true)
    cases global.own (key name) <;> cases global.extensible <;> rfl
  rw [gate]
  rfl

end JsProof.Test262.StringReplacePlain.PlainFlow
