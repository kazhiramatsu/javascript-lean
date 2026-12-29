import Test262EvalForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EvalForeign.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


open GeneratorMeta (ascii)

def scriptText (callee code expect : String) :=
  "var x='local';var result;(function(){var eval=" ++ callee ++ ";eval('" ++ code ++ "');result=x;}());assert.sameValue(result,'" ++ expect ++ "');"
def other := "$262.createRealm().global.eval"
def innerBody := "var x=\"remote\";"

theorem crossed : test (scriptText other innerBody "local") = true := by kernel_rfl
theorem wrongResult : test (scriptText other innerBody "remote") = false := by kernel_rfl
theorem shadow : test (scriptText "eval" innerBody "local") = false := by kernel_rfl
theorem missingInit : test (scriptText other "var x;" "local") = false := by kernel_rfl
theorem altered : test (scriptText other (innerBody ++ "var y;") "local") = false := by kernel_rfl
theorem strictCaller (source : String) : ¬ Pass true source := by intro done; cases done.1
theorem same : check ⟨[49],ascii "var x='1';",[49]⟩ = true := by kernel_rfl
theorem bareText : check ⟨[],ascii "x='Y';",[]⟩ = false := by kernel_rfl
theorem foreignBlocked : dispatch ⟨EvalOtherRealm.fresh,EvalOtherRealm.fresh⟩ false [] = none := by kernel_rfl


end JsProof.Test262.EvalForeign.Tests

#print axioms JsProof.Test262.EvalForeign.text
#print axioms JsProof.Test262.EvalForeign.lex
#print axioms JsProof.Test262.EvalForeign.Program
#print axioms JsProof.Test262.EvalForeign.Read.body
#print axioms JsProof.Test262.EvalForeign.Read.script
#print axioms JsProof.Test262.EvalForeign.parse
#print axioms JsProof.Test262.EvalForeign.inner
#print axioms JsProof.Test262.EvalForeign.fullBody
#print axioms JsProof.Test262.EvalForeign.allocated
#print axioms JsProof.Test262.EvalForeign.install
#print axioms JsProof.Test262.EvalForeign.installed
#print axioms JsProof.Test262.EvalForeign.created
#print axioms JsProof.Test262.EvalForeign.launch
#print axioms JsProof.Test262.EvalForeign.home
#print axioms JsProof.Test262.EvalForeign.away
#print axioms JsProof.Test262.EvalForeign.launched
#print axioms JsProof.Test262.EvalForeign.loading
#print axioms JsProof.Test262.EvalForeign.localEval
#print axioms JsProof.Test262.EvalForeign.engine
#print axioms JsProof.Test262.EvalForeign.dispatch
#print axioms JsProof.Test262.EvalForeign.before
#print axioms JsProof.Test262.EvalForeign.after
#print axioms JsProof.Test262.EvalForeign.Imported
#print axioms JsProof.Test262.EvalForeign.Evaluated
#print axioms JsProof.Test262.EvalForeign.selected
#print axioms JsProof.Test262.EvalForeign.isolated
#print axioms JsProof.Test262.EvalForeign.save
#print axioms JsProof.Test262.EvalForeign.finalState
#print axioms JsProof.Test262.EvalForeign.Observed
#print axioms JsProof.Test262.EvalForeign.observe
#print axioms JsProof.Test262.EvalForeign.Observed.eq
#print axioms JsProof.Test262.EvalForeign.check
#print axioms JsProof.Test262.EvalForeign.Effects
#print axioms JsProof.Test262.EvalForeign.check_iff
#print axioms JsProof.Test262.EvalForeign.Pass
#print axioms JsProof.Test262.EvalForeign.pass_sloppy
#print axioms JsProof.Test262.EvalForeign.replay
#print axioms JsProof.Test262.EvalForeign.Tests.crossed
#print axioms JsProof.Test262.EvalForeign.Tests.wrongResult
#print axioms JsProof.Test262.EvalForeign.Tests.shadow
#print axioms JsProof.Test262.EvalForeign.Tests.missingInit
#print axioms JsProof.Test262.EvalForeign.Tests.altered
#print axioms JsProof.Test262.EvalForeign.Tests.strictCaller
#print axioms JsProof.Test262.EvalForeign.Tests.same
#print axioms JsProof.Test262.EvalForeign.Tests.bareText
#print axioms JsProof.Test262.EvalForeign.Tests.foreignBlocked
