import FlowClassRegExpLegacyRun

/-! The cut lexer and parser are shared by both semantics. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpLegacyMatch.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
