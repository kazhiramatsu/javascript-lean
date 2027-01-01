import FlowClassRegExpModifierFile
import Test262RegExpModifierParts

/-! The segmented lexer yields the very same program and Flow trace.
    Evaluation checkpoints can be combined with ModifierFlow.append. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

def PartsPass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (RegExpModifierParts.lex ss) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem parts_iff {strict effective} :
    PartsPass strict effective ↔ RegExpModifierParts.Pass strict effective :=
  ⟨fun ⟨ss,ts,p,l,r,w⟩ => ⟨ss,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨ss,ts,p,l,r,w⟩ => ⟨ss,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpModifier.ModifierFlow
