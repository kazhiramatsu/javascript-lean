import FlowClassRegExpEscapeFile
import Test262RegExpEscapeParts

/-! With segmented lexing the source has a single parse. Its VM
    execution uses the same program and intermediate bindings. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscape.EscapeFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open RegExpMatch.AccessFlow (path path_effect resolves)

def PartsPass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (RegExpModifierParts.lex ss) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem parts_iff {strict effective} :
    PartsPass strict effective ↔ RegExpEscapeParts.Pass strict effective :=
  ⟨fun ⟨ss,ts,p,l,r,w⟩ => ⟨ss,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨ss,ts,p,l,r,w⟩ => ⟨ss,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpEscape.EscapeFlow
