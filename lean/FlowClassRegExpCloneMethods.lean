import FlowClassRegExpCloneSource
import FlowClassStringFlagProtocol
import FlowClassRegExpEntry

/-! The hidden pattern and admission policy are properties of the
    receiver. The prototype and species getter use the native dispatch table.
    String conversion keeps its ordinary method dispatcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open StringScripts (State World)
open StringScripts.StringFlow (V OutcomeCode fire fires)
open Flow.Linear (machine)
open Flow.Effect (Implements)
open RegExpCoercion.CoerceFlow (native native_iff)

def methods (scope : Scope) :=
  (table scope (fun fn recv _ => StringScripts.StringFlow.dispatch fn recv)).strings

theorem methods_models (scope) : Flow.StringPlan.Models (methods scope) (ops scope).strings :=
  ⟨⟨lookup_iff scope,fun _ _ => rfl,StringScripts.StringFlow.models.call⟩,probe_iff scope⟩

def constructorTable (scope : Scope) : Flow.PatternConstruction.Methods State :=
  ⟨methods scope,RegExpCoercion.CoerceFlow.native scope,fire⟩

theorem constructor_models (scope original accepts) :
    Flow.PatternConstruction.Models (constructorTable scope)
      {RegExpMatch.nativeOps scope 0 none with original, accepts} :=
  ⟨methods_models scope,native_iff scope,fires⟩

def supplied (scope : Scope)
    (construct : ObjectId → ObjectId → Values.Text → OutcomeCode RegExpMatchAll.Matcher) :
    Flow.PatternClone.Methods State Empty Empty :=
  ⟨(methods scope).conversion,RegExpCoercion.CoerceFlow.native scope,construct⟩

theorem supplied_models {scope extra} {invoke : RegExpMatch.Construct} {construct}
    (ok : ∀ c i f, Implements machine (construct c i f) (fun h => invoke h c i f)) :
    Flow.PatternClone.Models machine (supplied scope construct)
      (RegExpMatch.operations scope extra invoke) :=
  ⟨(methods_models scope).convert,native_iff scope,ok⟩

end JsProof.Test262.StringFlags.FlagFlow
