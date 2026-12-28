import Test262ChainEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainEval.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def sample (first call inner arrow : String) :=
  "const a='outer';function fn(){const a='near';return eval" ++ call ++ "('" ++ inner ++ "');}" ++
  "assert.sameValue(fn(),'" ++ first ++ "','one');const b=(a" ++ arrow ++ "eval?.('a'))('argument');" ++
  "assert.sameValue(b,'outer','two');"

example : accepts (sample "outer" "?." "a;" "=>") = true := by kernel_rfl
example : accepts (sample "near" "?." "a" "=>") = false := by kernel_rfl

example : accepts (sample "outer" "" "a" "=>") = false := by kernel_rfl
example : accepts (sample "outer" "?." "a;b" "=>") = false := by kernel_rfl
example : accepts (sample "outer" "?." "b" "=>") = false := by kernel_rfl
example : accepts (sample "outer" "?." "a" "/*\n*/=>") = false := by kernel_rfl
example : accepts (sample "outer" "?." "a" "=>" ++ "eval?.('x');") = false := by kernel_rfl


end JsProof.Test262.ChainEval.Tests

#print axioms JsProof.Test262.ChainEval.Caller
#print axioms JsProof.Test262.ChainEval.root
#print axioms JsProof.Test262.ChainEval.Caller.enter
#print axioms JsProof.Test262.ChainEval.intrinsic
#print axioms JsProof.Test262.ChainEval.before_global
#print axioms JsProof.Test262.ChainEval.local_read
#print axioms JsProof.Test262.ChainEval.global_read
#print axioms JsProof.Test262.ChainEval.expression
#print axioms JsProof.Test262.ChainEval.decode
#print axioms JsProof.Test262.ChainEval.CheckedSource
#print axioms JsProof.Test262.ChainEval.decoded
#print axioms JsProof.Test262.ChainEval.source_iff
#print axioms JsProof.Test262.ChainEval.engine
#print axioms JsProof.Test262.ChainEval.contrast
#print axioms JsProof.Test262.ChainEval.deliver
#print axioms JsProof.Test262.ChainEval.ops
#print axioms JsProof.Test262.ChainEval.call
#print axioms JsProof.Test262.ChainEval.dispatched
#print axioms JsProof.Test262.ChainEval.unsupported
#print axioms JsProof.Test262.ChainEval.client
#print axioms JsProof.Test262.ChainEval.client_eq
#print axioms JsProof.Test262.ChainEval.via_global
#print axioms JsProof.Test262.ChainEval.client_iff
#print axioms JsProof.Test262.ChainEval.uses_global
#print axioms JsProof.Test262.ChainEval.value
#print axioms JsProof.Test262.ChainEval.Program
#print axioms JsProof.Test262.ChainEval.leave
#print axioms JsProof.Test262.ChainEval.restored
#print axioms JsProof.Test262.ChainEval.probe
#print axioms JsProof.Test262.ChainEval.probe_iff
#print axioms JsProof.Test262.ChainEval.checkFor
#print axioms JsProof.Test262.ChainEval.check
#print axioms JsProof.Test262.ChainEval.Valid
#print axioms JsProof.Test262.ChainEval.checkFor_iff
#print axioms JsProof.Test262.ChainEval.after
#print axioms JsProof.Test262.ChainEval.Effects
#print axioms JsProof.Test262.ChainEval.check_iff
#print axioms JsProof.Test262.ChainEval.different
#print axioms JsProof.Test262.ChainEval.lex
#print axioms JsProof.Test262.ChainEval.Read.initializer
#print axioms JsProof.Test262.ChainEval.Read.indirect
#print axioms JsProof.Test262.ChainEval.Read.expected
#print axioms JsProof.Test262.ChainEval.Read.script
#print axioms JsProof.Test262.ChainEval.parse
#print axioms JsProof.Test262.ChainEval.parse_iff
#print axioms JsProof.Test262.ChainEval.Pass
#print axioms JsProof.Test262.ChainEval.pass_both
#print axioms JsProof.Test262.ChainEval.replay
#print axioms JsProof.Test262.ChainEval.Pass.effects
