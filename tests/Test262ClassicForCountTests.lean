import Test262ClassicForCount
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForCount.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def source (keyword expected : String) :=
  "let z=2;let s=0;for(" ++ keyword ++ " x=3;z<5;z++){s+=x+z;}" ++
  "assert.sameValue(s," ++ expected ++ ",'The value of `s` is `2`');"

example : accepted (source "let" "18") = true := by kernel_rfl
example : accepted (source "const" "17") = false := by kernel_rfl

example : accepted (source "const" "18") = true := by kernel_rfl
example : accepted (source "var" "18") = false := by kernel_rfl
example : accepted (source "const" "18" ++ "s=8;") = false := by kernel_rfl

def single (kind value : String) :=
  "var value;for(let[x]=[14];;){value=x;break;}" ++
  "assert.sameValue(typeof x,'" ++ kind ++ "','binding is block-scoped');" ++
  "assert.sameValue(value," ++ value ++ ");"
example : accepted (single "undefined" "14") = true := by kernel_rfl
example : accepted (single "number" "14") = false := by kernel_rfl
example : accepted (single "undefined" "15") = false := by kernel_rfl

example : (current true 4 10).address = some (.iteration 0) := (read_at true 4 10).2
example : (current false 4 10).address = some (.iteration 11) := (read_at false 4 10).2
example : total 3 2 3 = 18 := by rfl


end JsProof.Test262.ClassicForCount.Tests

#print axioms JsProof.Test262.ClassicForCount.total
#print axioms JsProof.Test262.ClassicForCount.prior
#print axioms JsProof.Test262.ClassicForCount.current
#print axioms JsProof.Test262.ClassicForCount.State
#print axioms JsProof.Test262.ClassicForCount.start
#print axioms JsProof.Test262.ClassicForCount.atStep
#print axioms JsProof.Test262.ClassicForCount.next
#print axioms JsProof.Test262.ClassicForCount.testing
#print axioms JsProof.Test262.ClassicForCount.add
#print axioms JsProof.Test262.ClassicForCount.loop
#print axioms JsProof.Test262.ClassicForCount.result
#print axioms JsProof.Test262.ClassicForCount.remaining
#print axioms JsProof.Test262.ClassicForCount.progress
#print axioms JsProof.Test262.ClassicForCount.execution
#print axioms JsProof.Test262.ClassicForCount.copied
#print axioms JsProof.Test262.ClassicForCount.binding
#print axioms JsProof.Test262.ClassicForCount.constant
#print axioms JsProof.Test262.ClassicForCount.distinct
#print axioms JsProof.Test262.ClassicForCount.read_at
#print axioms JsProof.Test262.ClassicForCount.sum_formula
#print axioms JsProof.Test262.ClassicForCount.bound
#print axioms JsProof.Test262.ClassicForCount.precise
#print axioms JsProof.Test262.ClassicForCount.one
#print axioms JsProof.Test262.ClassicForCount.pull
#print axioms JsProof.Test262.ClassicForCount.cleanup
#print axioms JsProof.Test262.ClassicForCount.close
#print axioms JsProof.Test262.ClassicForCount.Current
#print axioms JsProof.Test262.ClassicForCount.outer
#print axioms JsProof.Test262.ClassicForCount.singleLoop
#print axioms JsProof.Test262.ClassicForCount.singleEnd
#print axioms JsProof.Test262.ClassicForCount.observed
#print axioms JsProof.Test262.ClassicForCount.Bound
#print axioms JsProof.Test262.ClassicForCount.bound_one
#print axioms JsProof.Test262.ClassicForCount.Program
#print axioms JsProof.Test262.ClassicForCount.check
#print axioms JsProof.Test262.ClassicForCount.Summed
#print axioms JsProof.Test262.ClassicForCount.Observed
#print axioms JsProof.Test262.ClassicForCount.check_iff
#print axioms JsProof.Test262.ClassicForCount.lex
#print axioms JsProof.Test262.ClassicForCount.count
#print axioms JsProof.Test262.ClassicForCount.bound_recovered
#print axioms JsProof.Test262.ClassicForCount.destructured
#print axioms JsProof.Test262.ClassicForCount.parse
#print axioms JsProof.Test262.ClassicForCount.Pass
#print axioms JsProof.Test262.ClassicForCount.pass_both
#print axioms JsProof.Test262.ClassicForCount.replay
