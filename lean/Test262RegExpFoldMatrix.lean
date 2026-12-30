import Test262RegExpFoldMatrixRead
import Test262RegExpFoldMatrixPieces
import Test262Source

/-! Complete Script pass under the usual pristine intrinsics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldMatrix
open Objects
open Values (Text Number)
open RegExpSimple (Edition fold)
open RegExpRunPlus (Matches Scalars Scalar pattern subject restored allocation)
open RegExpUnicode (units)
open StringScripts (World)
open RegExpUnicodeExec (initial primitive invoke invoked Invoked)
open RegExpSteps (ops)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body, headerOK header = true ∧
    effective = script strict (header ++ body) ∧ Correct body

theorem pass {raw header : String} {s : Snapshot}
    (bind : raw = header ++ s.source) (comment : headerOK header = true)
    (ok : s.check = true) : ∀ strict, Pass strict (script strict raw) :=
  fun strict => ⟨header,s.source,comment,congrArg (script strict) bind,correct ok⟩

end JsProof.Test262.RegExpFoldMatrix
