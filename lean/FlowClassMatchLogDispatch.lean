import FlowClassMatchLogConversion

/-! The borrowed matcher and the constructor share their effectful lookup and conversion operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}

def conversions (c : Context) (x : Actions) : Flow.StringPlan.Methods State :=
  ⟨⟨lookup c x,StringFlags.callable,fun fn v _ => invoke c x fn v⟩,probe c x⟩

theorem converts (c x) : Flow.StringPlan.Models (conversions c x) (strings c x) := by
  refine ⟨⟨lookup_iff c x,fun _ _ => rfl,?_⟩,probe_iff c x⟩
  intro fn v args h out t
  rw [Flow.Linear.runs_iff]
  exact (invoke_effect c x fn v args h) ▸ Iff.rfl

def constructor (c : Context) (x : Actions) : Flow.PatternConstruction.Methods State :=
  ⟨conversions c x,handler c x,fire⟩

theorem ctor_models (c x) :
    Flow.PatternConstruction.Models (constructor c x) (constructorOps c x) :=
  ⟨converts c x,handles c x,fires⟩

end JsProof.Test262.RegExpMatchOrder.OrderFlow
