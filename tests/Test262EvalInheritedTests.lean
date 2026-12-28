import Test262EvalInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EvalInherited.Tests

def test (s : String) (strict : Bool) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


open GeneratorMeta (ascii)
def counter (s n : String) :=
  "eval('" ++ s ++ " count += 1;');assert.sameValue(count," ++ n ++ ");"
def raising (c s : String) :=
  "assert.throws(" ++ c ++ ",function(){eval('" ++ s ++ "');});"
def deniedSource :=
  raising "SyntaxError" "var /*a*/ static;" ++ raising "SyntaxError" "with({}){}" ++
  raising "ReferenceError" "unresolvable=null;"
def accepted :=
  "var count=0;" ++ counter "var static;" "1" ++ counter "with({}){}" "2" ++
  counter "unresolvable=null;" "3"
theorem errors : test deniedSource true = true := by kernel_rfl
theorem increments : test accepted false = true := by kernel_rfl
theorem mismatched : test deniedSource false = false := by kernel_rfl
theorem rejected : test accepted true = false := by kernel_rfl
theorem swapped : succeeds true (.errors (ascii "with({}){}") (ascii "var static;")
    (ascii "unresolvable=null;")) = false := by kernel_rfl
theorem scanFailure : failEarly directStrict (ascii "with ({") initial = none := by kernel_rfl
theorem suppressed : test (raising "ReferenceError" "var static;" ++ raising "SyntaxError" "with({}){}" ++ raising "ReferenceError" "unresolvable=null;") true = false := by kernel_rfl
theorem ordinary : failEarly directSloppy (ascii "var static;") initial = none := by kernel_rfl
theorem extra : test (accepted ++ "count++;") false = false := by kernel_rfl
theorem stale : test ("var count=0;" ++ counter "var static;" "1" ++
  counter "with({}){}" "1" ++ counter "unresolvable=null;" "3") false = false := by kernel_rfl


end JsProof.Test262.EvalInherited.Tests

#print axioms JsProof.Test262.EvalInherited.LocalStore
#print axioms JsProof.Test262.EvalInherited.Tokens
#print axioms JsProof.Test262.EvalInherited.syntaxCtor
#print axioms JsProof.Test262.EvalInherited.syntaxProto
#print axioms JsProof.Test262.EvalInherited.syntaxPrototype
#print axioms JsProof.Test262.EvalInherited.initial
#print axioms JsProof.Test262.EvalInherited.fault
#print axioms JsProof.Test262.EvalInherited.freshFault
#print axioms JsProof.Test262.EvalInherited.inherited_syntax
#print axioms JsProof.Test262.EvalInherited.Rejection
#print axioms JsProof.Test262.EvalInherited.readEarly
#print axioms JsProof.Test262.EvalInherited.diagnose
#print axioms JsProof.Test262.EvalInherited.Evidence
#print axioms JsProof.Test262.EvalInherited.evidence
#print axioms JsProof.Test262.EvalInherited.parser
#print axioms JsProof.Test262.EvalInherited.failEarly
#print axioms JsProof.Test262.EvalInherited.failEarly_iff
#print axioms JsProof.Test262.EvalInherited.indirect_no_early
#print axioms JsProof.Test262.EvalInherited.firstError
#print axioms JsProof.Test262.EvalInherited.secondError
#print axioms JsProof.Test262.EvalInherited.lastError
#print axioms JsProof.Test262.EvalInherited.directStrict
#print axioms JsProof.Test262.EvalInherited.directSloppy
#print axioms JsProof.Test262.EvalInherited.Denied
#print axioms JsProof.Test262.EvalInherited.denied
#print axioms JsProof.Test262.EvalInherited.Counts
#print axioms JsProof.Test262.EvalInherited.countEffects
#print axioms JsProof.Test262.EvalInherited.modeChoice
#print axioms JsProof.Test262.EvalInherited.Program
#print axioms JsProof.Test262.EvalInherited.lex
#print axioms JsProof.Test262.EvalInherited.Read.raises
#print axioms JsProof.Test262.EvalInherited.Read.trial
#print axioms JsProof.Test262.EvalInherited.Read.increment
#print axioms JsProof.Test262.EvalInherited.Read.sequence
#print axioms JsProof.Test262.EvalInherited.parse
#print axioms JsProof.Test262.EvalInherited.succeeds
#print axioms JsProof.Test262.EvalInherited.Checked
#print axioms JsProof.Test262.EvalInherited.succeeds_iff
#print axioms JsProof.Test262.EvalInherited.Pass
#print axioms JsProof.Test262.EvalInherited.pass
#print axioms JsProof.Test262.EvalInherited.replay
#print axioms JsProof.Test262.EvalInherited.Tests.errors
#print axioms JsProof.Test262.EvalInherited.Tests.increments
#print axioms JsProof.Test262.EvalInherited.Tests.mismatched
#print axioms JsProof.Test262.EvalInherited.Tests.rejected
#print axioms JsProof.Test262.EvalInherited.Tests.swapped
#print axioms JsProof.Test262.EvalInherited.Tests.scanFailure
#print axioms JsProof.Test262.EvalInherited.Tests.suppressed
#print axioms JsProof.Test262.EvalInherited.Tests.ordinary
#print axioms JsProof.Test262.EvalInherited.Tests.extra
#print axioms JsProof.Test262.EvalInherited.Tests.stale
