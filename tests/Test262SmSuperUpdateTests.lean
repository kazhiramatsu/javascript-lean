import Test262SmSuperUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperUpdate.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "function F(){} F.prototype={test(){--super[1]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = some true := by kernel_rfl
example : inspect false "function F(){} F.prototype={test(){--super[1]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = some true := by kernel_rfl
example : inspect false "function F(){} F.prototype={test(){--super[1]}} var d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = none := by kernel_rfl
example : inspect true "function F(){} F.prototype={test(){--super[1]}}\nvar d=new F();d.test();class G{test(){super[1]\n++}}var d=new G();d.test();" = none := by kernel_rfl
example : inspect true "function F(){} F.prototype={test(){- -super[1]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = none := by kernel_rfl
example : inspect false "function F(){} F.prototype={test(){--super[2]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = none := by kernel_rfl
example : inspect false "function d(){} F.prototype={test(){--super[1]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();" = none := by kernel_rfl
example : inspect false "function F(){} F.prototype={test(){--super[1]}}\nvar d=new F();d.test();class G{test(){super[1]++}}var d=new G();d.test();d[1]" = none := by kernel_rfl

end JsProof.Test262.SmSuperUpdate.Tests

#print axioms JsProof.Test262.SmSuperUpdate.decrement
#print axioms JsProof.Test262.SmSuperUpdate.piece
#print axioms JsProof.Test262.SmSuperUpdate.scheme
#print axioms JsProof.Test262.SmSuperUpdate.lex
#print axioms JsProof.Test262.SmSuperUpdate.Program
#print axioms JsProof.Test262.SmSuperUpdate.invoke
#print axioms JsProof.Test262.SmSuperUpdate.parse
#print axioms JsProof.Test262.SmSuperUpdate.nan
#print axioms JsProof.Test262.SmSuperUpdate.numeric
#print axioms JsProof.Test262.SmSuperUpdate.arithmetic
#print axioms JsProof.Test262.SmSuperUpdate.sum
#print axioms JsProof.Test262.SmSuperUpdate.decimal
#print axioms JsProof.Test262.SmSuperUpdate.toKey
#print axioms JsProof.Test262.SmSuperUpdate.pending
#print axioms JsProof.Test262.SmSuperUpdate.location
#print axioms JsProof.Test262.SmSuperUpdate.act
#print axioms JsProof.Test262.SmSuperUpdate.Updated
#print axioms JsProof.Test262.SmSuperUpdate.applyStep
#print axioms JsProof.Test262.SmSuperUpdate.updated
#print axioms JsProof.Test262.SmSuperUpdate.method
#print axioms JsProof.Test262.SmSuperUpdate.home
#print axioms JsProof.Test262.SmSuperUpdate.prepared
#print axioms JsProof.Test262.SmSuperUpdate.changed
#print axioms JsProof.Test262.SmSuperUpdate.instance1
#print axioms JsProof.Test262.SmSuperUpdate.result
#print axioms JsProof.Test262.SmSuperUpdate.complete
#print axioms JsProof.Test262.SmSuperUpdate.second
#print axioms JsProof.Test262.SmSuperUpdate.proto
#print axioms JsProof.Test262.SmSuperUpdate.classHome
#print axioms JsProof.Test262.SmSuperUpdate.ready
#print axioms JsProof.Test262.SmSuperUpdate.instance2
#print axioms JsProof.Test262.SmSuperUpdate.done
#print axioms JsProof.Test262.SmSuperUpdate.Trace
#print axioms JsProof.Test262.SmSuperUpdate.trace
#print axioms JsProof.Test262.SmSuperUpdate.approved
#print axioms JsProof.Test262.SmSuperUpdate.Runs
#print axioms JsProof.Test262.SmSuperUpdate.approved_iff
#print axioms JsProof.Test262.SmSuperUpdate.Pass
#print axioms JsProof.Test262.SmSuperUpdate.verified
#print axioms JsProof.Test262.SmSuperUpdate.both
#print axioms JsProof.Test262.SmSuperUpdate.Pass.replay
