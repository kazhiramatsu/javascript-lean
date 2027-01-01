import FlowClassRegExpContextRun

/-! Both directions of the source-level equivalence use the same parse
    and the same fresh receiver, heap and flags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpContext.ContextFlow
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
open RegExpCursor.CursorFlow (ArrayResult methods models committed)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpMatch.AccessFlow (check_effect)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_effect observe_iff)
open Flow.PatternActions (text text_iff localFlags local_iff)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)
open StringFlags (Realm)
open Flow.Linear (Cell)

def Complete (p : Program) := ∃ u, Trace p u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,ran⟩
    apply verified
    rw [check,(trace_result.mp ran).1]
    rfl
  · rintro ⟨_,_,_,h,seen⟩
    have exec := (Flow.Linear.Commands.exact_run (call_effect ..)).mp (call_iff.mpr seen)
    exact ⟨⟨h,(start p).2.scope⟩,trace_result.mpr ⟨exec,rfl⟩⟩

theorem check_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨u,ran⟩
  rw [check,(trace_result.mp ran).1]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ RegExpContext.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpContext.ContextFlow
