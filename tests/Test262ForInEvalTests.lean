import Test262ForInEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def trial (declaration tail : String) :=
  "var __str,__evaluated,arr;__str='';__evaluated=eval(" ++
  "'for(" ++ declaration ++ "ind in (arr=[1,2,3,4]))__str+=arr[ind]" ++ tail ++ "');" ++
  "if(__evaluated!==__str){throw new Test262Error('result'+__evaluated);}" ++
  "if(!((__str.indexOf('12')!==-1)&&(__str.indexOf('2')!==-1)&&" ++
  "(__str.indexOf('')!==-1)&&(__str.indexOf('34')!==-1))){throw new Test262Error('missing');}"

example : accepted (trial "var " "") = true := by kernel_rfl
example : accepted (trial "" "") = false := by kernel_rfl
example : check ⟨false,.object [50] [49] [52] [51],[[49,50,51,52]]⟩ = true := by kernel_rfl
example : accepted (trial "var " ";ind='x'") = false := by kernel_rfl
example : accepted (trial "var " ";__str=0") = false := by kernel_rfl
example : accepted (trial "let " "") = false := by kernel_rfl
example : accepted (trial "var " "" ++ "ind;") = false := by kernel_rfl
example : check ⟨false,.object [50] [49] [52] [51],[[50,49,52,51]]⟩ = false := by kernel_rfl
example : found [55357,56832] [56832] = true := by kernel_rfl
example : series .bitAnd [49] [[50],[49]] = (false,[[50],[49]]) := by kernel_rfl
example : series .short [49] [[50],[49]] = (false,[[50]]) := by kernel_rfl
example : (writes (initial true true) [[50],[49]]).outer = none := by kernel_rfl
example : (writes (initial true false) [[50],[49]]).outer = some (some [49]) := by kernel_rfl
example : (writes (initial false true) [[50],[49]]).outer = some (some [49]) := by kernel_rfl

end JsProof.Test262.ForInEval.Tests

#print axioms JsProof.Test262.ForInEval.found
#print axioms JsProof.Test262.ForInEval.found_iff
#print axioms JsProof.Test262.ForInEval.minusOne
#print axioms JsProof.Test262.ForInEval.index_ne
#print axioms JsProof.Test262.ForInEval.comparison
#print axioms JsProof.Test262.ForInEval.Join
#print axioms JsProof.Test262.ForInEval.bit
#print axioms JsProof.Test262.ForInEval.both
#print axioms JsProof.Test262.ForInEval.numeric
#print axioms JsProof.Test262.ForInEval.series
#print axioms JsProof.Test262.ForInEval.success
#print axioms JsProof.Test262.ForInEval.all_calls
#print axioms JsProof.Test262.ForInEval.fetch
#print axioms JsProof.Test262.ForInEval.fetched
#print axioms JsProof.Test262.ForInEval.display
#print axioms JsProof.Test262.ForInEval.State
#print axioms JsProof.Test262.ForInEval.bindKey
#print axioms JsProof.Test262.ForInEval.update
#print axioms JsProof.Test262.ForInEval.visit
#print axioms JsProof.Test262.ForInEval.visited
#print axioms JsProof.Test262.ForInEval.Result
#print axioms JsProof.Test262.ForInEval.carry
#print axioms JsProof.Test262.ForInEval.nonempty
#print axioms JsProof.Test262.ForInEval.Cells
#print axioms JsProof.Test262.ForInEval.initial
#print axioms JsProof.Test262.ForInEval.Cells.write
#print axioms JsProof.Test262.ForInEval.Cells.read
#print axioms JsProof.Test262.ForInEval.Cells.outer
#print axioms JsProof.Test262.ForInEval.assigned
#print axioms JsProof.Test262.ForInEval.writes
#print axioms JsProof.Test262.ForInEval.last
#print axioms JsProof.Test262.ForInEval.survives
#print axioms JsProof.Test262.ForInEval.replay_bindings
#print axioms JsProof.Test262.ForInEval.Literal
#print axioms JsProof.Test262.ForInEval.Literal.join
#print axioms JsProof.Test262.ForInEval.Literal.heap
#print axioms JsProof.Test262.ForInEval.Program
#print axioms JsProof.Test262.ForInEval.Program.run
#print axioms JsProof.Test262.ForInEval.TimeBound
#print axioms JsProof.Test262.ForInEval.run_iff
#print axioms JsProof.Test262.ForInEval.valid
#print axioms JsProof.Test262.ForInEval.check
#print axioms JsProof.Test262.ForInEval.valid_iff
#print axioms JsProof.Test262.ForInEval.Observed
#print axioms JsProof.Test262.ForInEval.check_iff
#print axioms JsProof.Test262.ForInEval.index
#print axioms JsProof.Test262.ForInEval.comparisonTokens
#print axioms JsProof.Test262.ForInEval.connective
#print axioms JsProof.Test262.ForInEval.checks
#print axioms JsProof.Test262.ForInEval.allQueries
#print axioms JsProof.Test262.ForInEval.compareText
#print axioms JsProof.Test262.ForInEval.observations
#print axioms JsProof.Test262.ForInEval.digitValue
#print axioms JsProof.Test262.ForInEval.arrayLiteral
#print axioms JsProof.Test262.ForInEval.dictionary
#print axioms JsProof.Test262.ForInEval.inner
#print axioms JsProof.Test262.ForInEval.Header
#print axioms JsProof.Test262.ForInEval.preamble
#print axioms JsProof.Test262.ForInEval.parse
#print axioms JsProof.Test262.ForInEval.Decoded
#print axioms JsProof.Test262.ForInEval.decoded
#print axioms JsProof.Test262.ForInEval.lex
#print axioms JsProof.Test262.ForInEval.Pass
#print axioms JsProof.Test262.ForInEval.pass_both
#print axioms JsProof.Test262.ForInEval.replay
