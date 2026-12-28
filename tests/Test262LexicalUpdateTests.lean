import Test262LexicalUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalUpdate.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def sample (body : String) := "assert.throws(TypeError,function(){for(const " ++ body ++ "});"

theorem zero_guard : accepted (sample "i=4;i<4;i++){}") = false := by kernel_rfl
theorem converted : accepted (sample "x in [6,5,4]){x++;}") = true := by kernel_rfl
theorem value : accepted (sample "x of [1,5,4]){x++}") = true := by kernel_rfl
theorem test_first : accepted (sample "i=0;i<5;i++){}") = true := by kernel_rfl
theorem restricted : accepted (sample "i=0;i<5;i/*\n*/++){}") = false := by kernel_rfl
theorem other_name : accepted (sample "x in [1,5,4]){i++;}") = false := by kernel_rfl
theorem extra : accepted (sample "x of [1,5,4]){x++}" ++ "void 0;") = false := by kernel_rfl
theorem mismatch : accepted
    "assert.throws(ReferenceError,function(){for(const x of [1,5,4]){x++}});" =
    false := by kernel_rfl

theorem counterfactual (i parent s strict) :
    let start := active i false (.primitive (.text [48])) s
    post strict (LexicalInit.bind i false parent) start =
      some (.ok (ForOf.Lexical.num 0),LexicalInit.initialized i false (ForOf.Lexical.num 1) start) :=
  mutable parent s strict zero_key zero_plus

end JsProof.Test262.LexicalUpdate.Tests

#print axioms JsProof.Test262.LexicalUpdate.numeric
#print axioms JsProof.Test262.LexicalUpdate.post
#print axioms JsProof.Test262.LexicalUpdate.active
#print axioms JsProof.Test262.LexicalUpdate.Computes
#print axioms JsProof.Test262.LexicalUpdate.mutable
#print axioms JsProof.Test262.LexicalUpdate.immutable
#print axioms JsProof.Test262.LexicalUpdate.zero_key
#print axioms JsProof.Test262.LexicalUpdate.zero_plus
#print axioms JsProof.Test262.LexicalUpdate.zero_ready
#print axioms JsProof.Test262.LexicalUpdate.one_ready
#print axioms JsProof.Test262.LexicalUpdate.assigned
#print axioms JsProof.Test262.LexicalUpdate.slots
#print axioms JsProof.Test262.LexicalUpdate.array
#print axioms JsProof.Test262.LexicalUpdate.literal
#print axioms JsProof.Test262.LexicalUpdate.current
#print axioms JsProof.Test262.LexicalUpdate.first_key
#print axioms JsProof.Test262.LexicalUpdate.first_value
#print axioms JsProof.Test262.LexicalUpdate.key
#print axioms JsProof.Test262.LexicalUpdate.item
#print axioms JsProof.Test262.LexicalUpdate.distinct_operands
#print axioms JsProof.Test262.LexicalUpdate.iterator
#print axioms JsProof.Test262.LexicalUpdate.noCall
#print axioms JsProof.Test262.LexicalUpdate.no_return
#print axioms JsProof.Test262.LexicalUpdate.Counts
#print axioms JsProof.Test262.LexicalUpdate.cleanup
#print axioms JsProof.Test262.LexicalUpdate.finish
#print axioms JsProof.Test262.LexicalUpdate.no_close
#print axioms JsProof.Test262.LexicalUpdate.iterator_close
#print axioms JsProof.Test262.LexicalUpdate.test
#print axioms JsProof.Test262.LexicalUpdate.increment
#print axioms JsProof.Test262.LexicalUpdate.machine
#print axioms JsProof.Test262.LexicalUpdate.inside
#print axioms JsProof.Test262.LexicalUpdate.guard_value
#print axioms JsProof.Test262.LexicalUpdate.prepared
#print axioms JsProof.Test262.LexicalUpdate.guarded
#print axioms JsProof.Test262.LexicalUpdate.classic
#print axioms JsProof.Test262.LexicalUpdate.skipped
#print axioms JsProof.Test262.LexicalUpdate.first
#print axioms JsProof.Test262.LexicalUpdate.initialValue
#print axioms JsProof.Test262.LexicalUpdate.head_value
#print axioms JsProof.Test262.LexicalUpdate.Result
#print axioms JsProof.Test262.LexicalUpdate.leave
#print axioms JsProof.Test262.LexicalUpdate.loop
#print axioms JsProof.Test262.LexicalUpdate.totals
#print axioms JsProof.Test262.LexicalUpdate.closed
#print axioms JsProof.Test262.LexicalUpdate.iteration
#print axioms JsProof.Test262.LexicalUpdate.enumerated
#print axioms JsProof.Test262.LexicalUpdate.iterated
#print axioms JsProof.Test262.LexicalUpdate.Program
#print axioms JsProof.Test262.LexicalUpdate.Program.reaches
#print axioms JsProof.Test262.LexicalUpdate.Program.argument
#print axioms JsProof.Test262.LexicalUpdate.Program.control
#print axioms JsProof.Test262.LexicalUpdate.attempt
#print axioms JsProof.Test262.LexicalUpdate.check
#print axioms JsProof.Test262.LexicalUpdate.Observation
#print axioms JsProof.Test262.LexicalUpdate.Observed
#print axioms JsProof.Test262.LexicalUpdate.checked
#print axioms JsProof.Test262.LexicalUpdate.reached
#print axioms JsProof.Test262.LexicalUpdate.check_iff
#print axioms JsProof.Test262.LexicalUpdate.lex
#print axioms JsProof.Test262.LexicalUpdate.classicHead
#print axioms JsProof.Test262.LexicalUpdate.arrayHead
#print axioms JsProof.Test262.LexicalUpdate.parse
#print axioms JsProof.Test262.LexicalUpdate.Pass
#print axioms JsProof.Test262.LexicalUpdate.pass_both
#print axioms JsProof.Test262.LexicalUpdate.replay
#print axioms JsProof.Test262.LexicalUpdate.Tests.zero_guard
#print axioms JsProof.Test262.LexicalUpdate.Tests.converted
#print axioms JsProof.Test262.LexicalUpdate.Tests.value
#print axioms JsProof.Test262.LexicalUpdate.Tests.test_first
#print axioms JsProof.Test262.LexicalUpdate.Tests.restricted
#print axioms JsProof.Test262.LexicalUpdate.Tests.other_name
#print axioms JsProof.Test262.LexicalUpdate.Tests.extra
#print axioms JsProof.Test262.LexicalUpdate.Tests.mismatch
#print axioms JsProof.Test262.LexicalUpdate.Tests.counterfactual
