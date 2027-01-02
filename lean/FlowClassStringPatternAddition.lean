import FlowClassStringPatternReplaceInvoke
import FlowAssignExprArithmetic
import Test262StringPatternTemplate

/-! Perform the left and right default-hint conversions before string
    concatenation. Reject a non-text or abrupt completion. The result
    is the whole template consumed by the substitution algorithm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternTemplate.TemplateFlow
open Objects
open Flow.Linear (machine effect sequence)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code fire fires)
open RegExpProtocol (Instance)
open StringPatternReplace (text)
open StringPatternReplace.ReplaceFlow (build build_iff verify verify_iff getMethod getMethod_iff)
open Values (Text)

def plus (s : Text) (v : V) : Code Text :=
  (require (Flow.AssignExpr.calculate (Strings.Plus.arithmetic operations)
    .add (text s) v)).bind fun
  | .primitive (.text x) => .done x
  | _ => .blocked "expected concatenated text"

theorem plus_iff {s v h u t} :
    Flow.Runs machine (plus s v) h u t ↔ Strings.Plus.Adds operations h s v u t := by
  rw [plus,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,w,run,done⟩
    cases a with
    | primitive d =>
      cases d <;> cases done
      exact Flow.AssignExpr.calculation_iff.mp (require_iff.mp run)
    | _ => cases done
  intro made
  exact ⟨text u,t,require_iff.mpr (Flow.AssignExpr.calculation_iff.mpr made),.done⟩

def argument : Expr → Code V
  | .value d => .done (.primitive d)
  | .plus s d => (plus s (.primitive d)).bind fun t => .done (text t)

theorem argument_iff {h x v t} :
    Flow.Runs machine (argument x) h v t ↔ Evaluated h x v t := by
  constructor
  · intro ran
    cases x with
    | value => cases ran; exact .value
    | plus =>
      obtain ⟨_,_,sum,done⟩ := Flow.Runs.bind_iff.mp ran
      cases done
      exact .plus (plus_iff.mp sum)
  intro seen
  cases seen with
  | value => exact .done
  | plus sum => exact .bind (plus_iff.mpr sum) .done

end JsProof.Test262.StringPatternTemplate.TemplateFlow
