import FlowClassRegExpLiteralSource
import Test262RegExpDelimiter

/-! Relate the delimiter scanner's accepted spelling and the numbered
    context pattern to execution on the same fresh receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDelimiter.DelimiterFlow
open RegExpContext.ContextFlow (Complete complete_iff)

theorem source {ts p} (hit : parse ts = some p) : ∃ spelling, Decoded spelling p.source := by
  obtain ⟨name,rx,c,got,rfl⟩ := RegExpLiteral.Parser.parse_literal hit
  exact ⟨name,decoded got⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpDelimiterScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ (∃ spelling, Decoded spelling p.source) ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpDelimiter.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,_,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,source r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpDelimiter.DelimiterFlow
