import FlowClassPlainSearch

/-! Only inline replacement expressions construct their function here.
    Named declarations must still resolve to their original function. -/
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

def replacement : Replacement → Code Offered
  | .datum d => .done (.primitive d)
  | .inline b => (make "").bind fun i => .done (.closure i b)
  | .named id b => named id b
  | .hoisted id => (RegExpMatch.AccessFlow.check (binding id .undef)).bind fun _ =>
      .done (.primitive .undef)

theorem replacement_iff {h r v t} :
    Runs machine (replacement r) h v t ↔ Supplied h r v t := by
  constructor
  · intro run
    cases r with
    | datum => cases run; exact .datum
    | inline =>
      obtain ⟨_,_,made,done⟩ := Flow.Runs.bind_iff.mp run
      cases done
      exact .inline (make_iff.mp made)
    | named => exact named_iff.mp run
    | hoisted =>
      obtain ⟨_,_,read,done⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨ok,rfl⟩ := (check_effect ..).run.mp read
      cases done
      exact .hoisted (checked.mp ok)
  intro supplied
  cases supplied with
  | datum => exact .done
  | inline made => exact .bind (make_iff.mpr made) .done
  | named read node => exact named_iff.mpr (.named read node)
  | hoisted ok => exact .bind ((check_effect ..).run.mpr ⟨checked.mpr ok,rfl⟩) .done

end JsProof.Test262.StringReplacePlain.PlainFlow
