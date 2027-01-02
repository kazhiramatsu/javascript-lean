import FlowClassRegExpSetProgram
import FlowClassRegExpSetEngine
import FlowClassRegExpFoldCase
import Test262RegExpCodePoint
import Test262RegExpSetAlias
import Test262RegExpLink

/-! Instantiate the common program for Unicode tests, property aliases and
    backreferences. The compiler's result selects the matching algorithm. -/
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

def codePoint : Engine RegExpCodePoint.Rule
  | .full p => unicode .ecma2025 methods ops p
  | .folding q => folded methods ops q.rule

theorem codePoint_models : Models codePoint RegExpCodePoint.language := by
  intro p i s
  cases p with
  | full p => exact unicode_iff models .ecma2025 p i s
  | folding q => exact folded_iff models q.rule i s

theorem aliases : Models (propertyRun methods ops) RegExpSetAlias.language :=
  propertyRun_iff models

theorem links : Models (linked methods ops) RegExpLink.language :=
  linked_iff models

end JsProof.Test262.RegExpSetSite.SiteFlow
