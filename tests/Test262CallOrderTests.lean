import Test262CallOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallOrder.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def plus := "function f_arg(x,y,z){return z;}if(f_arg(x=2,y=x,x+y)!==4){throw new Test262Error('bad'+(f_arg(x=2,y=x,x+y)));}"
def empty := "function foo(){}foo(...[ ],);"
def abrupt := "var x=function(){throw 'A';};var y=function(){throw 'B';};function f_arg(){}try{f_arg(x(),y());throw new Test262Error('call'+(f_arg(x(),y())));}catch(e){if(e==='B'){throw new Test262Error('second');}else{if(e!=='A'){throw new Test262Error('other'+(e));}}}"
theorem sumWorks : test plus = true := by kernel_rfl
theorem spreadWorks : test empty true = true := by kernel_rfl
theorem thrown : test abrupt true = true := by kernel_rfl
theorem unboundFirst : check (.unbound 3) = true := by kernel_rfl
theorem sloppy : succeeds false (.assign 2) = true := by kernel_rfl
theorem later : succeeds false (.sum 2 2) = false := by kernel_rfl
theorem illegal : test plus true = false := by kernel_rfl
theorem strictReject : succeeds true (.assign 2) = false := by kernel_rfl
theorem wrongCatch : check (.throws [65] [66] [65] [65]) = false := by kernel_rfl
theorem wrongValue : check (.throws [65] [66] [66] [66]) = false := by kernel_rfl
theorem extra : test (empty ++ "foo();") = false := by kernel_rfl
theorem elision : test "function foo(){}foo(...[,],);" = false := by kernel_rfl
theorem noElement : test "function foo(){}foo(,);" = false := by kernel_rfl
theorem brokenThrow : test "var x=function(){throw\n'A';};" = false := by kernel_rfl


end JsProof.Test262.CallOrder.Tests

#print axioms JsProof.Test262.CallOrder.V
#print axioms JsProof.Test262.CallOrder.Tokens
#print axioms JsProof.Test262.CallOrder.Program
#print axioms JsProof.Test262.CallOrder.scan
#print axioms JsProof.Test262.CallOrder.lex
#print axioms JsProof.Test262.CallOrder.Read.number
#print axioms JsProof.Test262.CallOrder.Read.done
#print axioms JsProof.Test262.CallOrder.Read.decl
#print axioms JsProof.Test262.CallOrder.Read.call
#print axioms JsProof.Test262.CallOrder.Read.tail
#print axioms JsProof.Test262.CallOrder.Read.fail
#print axioms JsProof.Test262.CallOrder.Read.diagnostic
#print axioms JsProof.Test262.CallOrder.Read.assign
#print axioms JsProof.Test262.CallOrder.Read.unboundArgs
#print axioms JsProof.Test262.CallOrder.Read.catcher
#print axioms JsProof.Test262.CallOrder.Read.unbound
#print axioms JsProof.Test262.CallOrder.Read.sumArgs
#print axioms JsProof.Test262.CallOrder.Read.sum
#print axioms JsProof.Test262.CallOrder.Read.closure
#print axioms JsProof.Test262.CallOrder.Read.calls
#print axioms JsProof.Test262.CallOrder.Read.throws
#print axioms JsProof.Test262.CallOrder.Read.spread
#print axioms JsProof.Test262.CallOrder.parse
#print axioms JsProof.Test262.CallOrder.Body
#print axioms JsProof.Test262.CallOrder.functionId
#print axioms JsProof.Test262.CallOrder.Body.name
#print axioms JsProof.Test262.CallOrder.Body.length
#print axioms JsProof.Test262.CallOrder.start
#print axioms JsProof.Test262.CallOrder.target
#print axioms JsProof.Test262.CallOrder.apply
#print axioms JsProof.Test262.CallOrder.ops
#print axioms JsProof.Test262.CallOrder.invoke
#print axioms JsProof.Test262.CallOrder.read
#print axioms JsProof.Test262.CallOrder.write
#print axioms JsProof.Test262.CallOrder.copy
#print axioms JsProof.Test262.CallOrder.sum
#print axioms JsProof.Test262.CallOrder.writes
#print axioms JsProof.Test262.CallOrder.reads
#print axioms JsProof.Test262.CallOrder.addClosure
#print axioms JsProof.Test262.CallOrder.functions
#print axioms JsProof.Test262.CallOrder.call
#print axioms JsProof.Test262.CallOrder.layout
#print axioms JsProof.Test262.CallOrder.first
#print axioms JsProof.Test262.CallOrder.noBody
#print axioms JsProof.Test262.CallOrder.spread
#print axioms JsProof.Test262.CallOrder.finish
#print axioms JsProof.Test262.CallOrder.left
#print axioms JsProof.Test262.CallOrder.right
#print axioms JsProof.Test262.CallOrder.addition
#print axioms JsProof.Test262.CallOrder.xSet
#print axioms JsProof.Test262.CallOrder.ySet
#print axioms JsProof.Test262.CallOrder.text
#print axioms JsProof.Test262.CallOrder.nextSees
#print axioms JsProof.Test262.CallOrder.firstMissing
#print axioms JsProof.Test262.CallOrder.firstThrow
#print axioms JsProof.Test262.CallOrder.copySees
#print axioms JsProof.Test262.CallOrder.thirdReads
#print axioms JsProof.Test262.CallOrder.strictNoWrite
#print axioms JsProof.Test262.CallOrder.noExtra
#print axioms JsProof.Test262.CallOrder.Invocation
#print axioms JsProof.Test262.CallOrder.plan
#print axioms JsProof.Test262.CallOrder.expect
#print axioms JsProof.Test262.CallOrder.catchAs
#print axioms JsProof.Test262.CallOrder.finishAs
#print axioms JsProof.Test262.CallOrder.run
#print axioms JsProof.Test262.CallOrder.Runs
#print axioms JsProof.Test262.CallOrder.run_iff
#print axioms JsProof.Test262.CallOrder.unbound
#print axioms JsProof.Test262.CallOrder.firstOnly
#print axioms JsProof.Test262.CallOrder.emptyTrace
#print axioms JsProof.Test262.CallOrder.succeeds
#print axioms JsProof.Test262.CallOrder.check
#print axioms JsProof.Test262.CallOrder.Effects
#print axioms JsProof.Test262.CallOrder.succeeds_iff
#print axioms JsProof.Test262.CallOrder.check_iff
#print axioms JsProof.Test262.CallOrder.Pass
#print axioms JsProof.Test262.CallOrder.pass_both
#print axioms JsProof.Test262.CallOrder.pass_sloppy
#print axioms JsProof.Test262.CallOrder.replay
#print axioms JsProof.Test262.CallOrder.Tests.sumWorks
#print axioms JsProof.Test262.CallOrder.Tests.spreadWorks
#print axioms JsProof.Test262.CallOrder.Tests.thrown
#print axioms JsProof.Test262.CallOrder.Tests.unboundFirst
#print axioms JsProof.Test262.CallOrder.Tests.sloppy
#print axioms JsProof.Test262.CallOrder.Tests.later
#print axioms JsProof.Test262.CallOrder.Tests.illegal
#print axioms JsProof.Test262.CallOrder.Tests.strictReject
#print axioms JsProof.Test262.CallOrder.Tests.wrongCatch
#print axioms JsProof.Test262.CallOrder.Tests.wrongValue
#print axioms JsProof.Test262.CallOrder.Tests.extra
#print axioms JsProof.Test262.CallOrder.Tests.elision
#print axioms JsProof.Test262.CallOrder.Tests.noElement
#print axioms JsProof.Test262.CallOrder.Tests.brokenThrow
