import Test262ForInResize
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInResize.Tests

def accepted (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def trial (length capacity offset count key expected : String) : String :=
  "let rab=CreateResizableArrayBuffer(" ++ length ++ "," ++ capacity ++ ");\n" ++
  "for(let ctor of ctors){ const ta=new ctor(rab," ++ offset ++ "," ++ count ++ ");" ++
  "let keys=''; for(const key in ta){keys+=" ++ key ++ ";}" ++
  "assert.sameValue(keys,'" ++ expected ++ "');}"

def fit := trial "24" "30" "0" "3" "key" "012"

theorem shortest : accepted fit = true := by kernel_rfl

theorem insufficient : accepted (trial "23" "30" "0" "3" "key" "012") = false := by kernel_rfl

theorem later_failure : (run ⟨24,30,3,[48,49,50]⟩ [[0,1,2],[0,2,1],[0,1,2]]) =
    .failed 1 [48,50,49] := by kernel_rfl

theorem cap : accepted (trial "30" "24" "0" "3" "key" "012") = false := by kernel_rfl

theorem offset : accepted (trial "40" "80" "1" "3" "key" "012") = false := by kernel_rfl

theorem count : accepted (trial "40" "80" "0" "2" "key" "012") = false := by kernel_rfl

theorem wrongKey : accepted (trial "40" "80" "0" "3" "keys" "012") = false := by kernel_rfl

theorem mutated : accepted (trial "40" "80" "0" "3" "key" "021") = false := by kernel_rfl

theorem trailing : accepted (fit ++ "keys;") = false := by kernel_rfl

theorem duplicate : ¬ Allowed (record ⟨24,30,3,[48,49,50]⟩ .float64) [0,1,2,1] := by
  intro h
  exact absurd h.1 (by decide)


end JsProof.Test262.ForInResize.Tests

#print axioms JsProof.Test262.ForInResize.Program
#print axioms JsProof.Test262.ForInResize.record
#print axioms JsProof.Test262.ForInResize.Valid
#print axioms JsProof.Test262.ForInResize.check
#print axioms JsProof.Test262.ForInResize.check_iff
#print axioms JsProof.Test262.ForInResize.fits
#print axioms JsProof.Test262.ForInResize.fixed
#print axioms JsProof.Test262.ForInResize.sequence
#print axioms JsProof.Test262.ForInResize.seq_iff
#print axioms JsProof.Test262.ForInResize.indices
#print axioms JsProof.Test262.ForInResize.enumerable
#print axioms JsProof.Test262.ForInResize.indices_iff
#print axioms JsProof.Test262.ForInResize.ascending
#print axioms JsProof.Test262.ForInResize.Allowed
#print axioms JsProof.Test262.ForInResize.allowed_iff
#print axioms JsProof.Test262.ForInResize.primary
#print axioms JsProof.Test262.ForInResize.alternative
#print axioms JsProof.Test262.ForInResize.digit
#print axioms JsProof.Test262.ForInResize.decimal
#print axioms JsProof.Test262.ForInResize.output
#print axioms JsProof.Test262.ForInResize.accumulate
#print axioms JsProof.Test262.ForInResize.concatenate
#print axioms JsProof.Test262.ForInResize.output_injective
#print axioms JsProof.Test262.ForInResize.accepted_iff
#print axioms JsProof.Test262.ForInResize.Ending
#print axioms JsProof.Test262.ForInResize.Ending.next
#print axioms JsProof.Test262.ForInResize.run
#print axioms JsProof.Test262.ForInResize.first_failure
#print axioms JsProof.Test262.ForInResize.Schedule
#print axioms JsProof.Test262.ForInResize.Family
#print axioms JsProof.Test262.ForInResize.ownOrder
#print axioms JsProof.Test262.ForInResize.ordered
#print axioms JsProof.Test262.ForInResize.next_iff
#print axioms JsProof.Test262.ForInResize.success_iff
#print axioms JsProof.Test262.ForInResize.alternative_failure
#print axioms JsProof.Test262.ForInResize.Boundary
#print axioms JsProof.Test262.ForInResize.boundary
#print axioms JsProof.Test262.ForInResize.parse
#print axioms JsProof.Test262.ForInResize.Diagnostic
#print axioms JsProof.Test262.ForInResize.diagnose_both
#print axioms JsProof.Test262.ForInResize.replay
#print axioms JsProof.Test262.ForInResize.Tests.shortest
#print axioms JsProof.Test262.ForInResize.Tests.insufficient
#print axioms JsProof.Test262.ForInResize.Tests.later_failure
#print axioms JsProof.Test262.ForInResize.Tests.cap
#print axioms JsProof.Test262.ForInResize.Tests.offset
#print axioms JsProof.Test262.ForInResize.Tests.count
#print axioms JsProof.Test262.ForInResize.Tests.wrongKey
#print axioms JsProof.Test262.ForInResize.Tests.mutated
#print axioms JsProof.Test262.ForInResize.Tests.trailing
#print axioms JsProof.Test262.ForInResize.Tests.duplicate
