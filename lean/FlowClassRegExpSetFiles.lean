import FlowClassRegExpSetLink

/-! One lexer, one program syntax and one VM acceptance condition for
    three compilers. The syntax still filters inputs for that compiler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSetSite.SiteFlow
open Objects
open Values (Text)
open RegExpSteps (ops)
open RegExpCursor.CursorFlow (methods models)
open Flow.PatternActions (propertyRun propertyRun_iff linked linked_iff folded folded_iff
  unicode unicode_iff)
variable {α : Type} {m : Language α} {engine : Engine α}

def Pass (m : Language α) (engine : Engine α) (strict : Bool) (effective : String) :=
  ∃ a b ts p, LexedWith (RegExpSetScan.lexCut a b) strict effective ts ∧
    parse m ts = some p ∧ Complete m engine p

theorem pass_iff (ok : Models engine m) {strict effective} :
    Pass m engine strict effective ↔
    ∃ a b ts p, LexedWith (RegExpSetScan.lexCut a b) strict effective ts ∧
      parse m ts = some p ∧ Verified m p :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff ok).mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff ok).mpr w⟩⟩

def CodePoints := Pass RegExpCodePoint.language codePoint
def Aliases := Pass RegExpSetAlias.language (propertyRun methods ops)
def Links := Pass RegExpLink.language (linked methods ops)

theorem codePoint_iff {strict effective} :
    CodePoints strict effective ↔ RegExpCodePoint.Pass strict effective :=
  pass_iff codePoint_models

theorem alias_iff {strict effective} :
    Aliases strict effective ↔ RegExpSetAlias.Pass strict effective :=
  pass_iff aliases

theorem link_iff {strict effective} :
    Links strict effective ↔ RegExpLink.Pass strict effective :=
  pass_iff links

end JsProof.Test262.RegExpSetSite.SiteFlow
