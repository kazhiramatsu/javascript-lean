import Test262SmMethodYield
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmMethodYield.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def synthetic (left right : Values.Text) (want : Nat) : Row :=
  ⟨⟨5,6⟩,⟨7,8⟩,⟨false,5,left⟩,⟨false,7,right⟩,true,⟨"first",want⟩,⟨"later",8⟩,true⟩
def sample := synthetic (GeneratorMeta.ascii "first") (GeneratorMeta.ascii "later") 6
def checkRow (r : Row) := (first SmClassMembers.start r).isSome
example : checkRow sample = true := by kernel_rfl
example : checkRow {sample with completed:=false} = false := by kernel_rfl
example : checkRow {sample with proto:=false} = false := by kernel_rfl
example : checkRow {sample with left:={sample.left with done:=true}} = false := by kernel_rfl
example : checkRow (synthetic (GeneratorMeta.ascii "later") (GeneratorMeta.ascii "first") 6) =
    false := by kernel_rfl
def repeated := {sample with right:={sample.right with sent:=sample.left.sent}, other:=⟨"first",8⟩}
example : checkRow repeated = false := by kernel_rfl
example : checkRow {repeated with inspect:=⟨"first",8⟩} = true := by kernel_rfl
example : (single true ⟨12,13⟩ SmClassMembers.start).isSome = false := by kernel_rfl
example : (single false ⟨12,13⟩ SmClassMembers.start).isSome = false := by kernel_rfl
example : inspect "function syntaxError(script){assert.throws(SyntaxError,function(){Function(script);});}\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nsyntaxError(\"b={*z)\");\nvar b={*g(){var a={[yield 5]:6,[yield 7]:8};return a;}}\nvar it=b.g();var next=it.next();assert.sameValue(next.done,false);assert.sameValue(next.value,5);next=it.next(\"first\");assert.sameValue(next.done,false);assert.sameValue(next.value,7);next=it.next(\"later\");assert.sameValue(next.done,true);assert.sameValue(next.value.first,6);assert.sameValue(next.value.later,8);assert.sameValue(b.g.hasOwnProperty(\"prototype\"),true);\nvar a={*b(c){\"use strict\";yield c;}};assert.sameValue(a.b(9).next().value,9);a={*[\"b\"](c){\"use strict\";return c;}};assert.sameValue(a.b(10).next().value,10);a={*g(){yield 4;}}\nassert.throws(TypeError,()=>{new a.g});" = some true := by kernel_rfl

end JsProof.Test262.SmMethodYield.Tests

#print axioms JsProof.Test262.SmMethodYield.piece
#print axioms JsProof.Test262.SmMethodYield.scheme
#print axioms JsProof.Test262.SmMethodYield.lex
#print axioms JsProof.Test262.SmMethodYield.Pair
#print axioms JsProof.Test262.SmMethodYield.Test
#print axioms JsProof.Test262.SmMethodYield.Reading
#print axioms JsProof.Test262.SmMethodYield.Row
#print axioms JsProof.Test262.SmMethodYield.Unary
#print axioms JsProof.Test262.SmMethodYield.Program
#print axioms JsProof.Test262.SmMethodYield.property
#print axioms JsProof.Test262.SmMethodYield.openMethod
#print axioms JsProof.Test262.SmMethodYield.begin
#print axioms JsProof.Test262.SmMethodYield.doneAt
#print axioms JsProof.Test262.SmMethodYield.resume
#print axioms JsProof.Test262.SmMethodYield.reading
#print axioms JsProof.Test262.SmMethodYield.prototype
#print axioms JsProof.Test262.SmMethodYield.generator
#print axioms JsProof.Test262.SmMethodYield.strictMethod
#print axioms JsProof.Test262.SmMethodYield.invalidNew
#print axioms JsProof.Test262.SmMethodYield.parse
#print axioms JsProof.Test262.SmMethodYield.fields
#print axioms JsProof.Test262.SmMethodYield.put
#print axioms JsProof.Test262.SmMethodYield.Written
#print axioms JsProof.Test262.SmMethodYield.put_iff
#print axioms JsProof.Test262.SmMethodYield.holder
#print axioms JsProof.Test262.SmMethodYield.instancePrototype
#print axioms JsProof.Test262.SmMethodYield.before
#print axioms JsProof.Test262.SmMethodYield.definition
#print axioms JsProof.Test262.SmMethodYield.payload
#print axioms JsProof.Test262.SmMethodYield.methodId
#print axioms JsProof.Test262.SmMethodYield.install
#print axioms JsProof.Test262.SmMethodYield.Installed
#print axioms JsProof.Test262.SmMethodYield.install_iff
#print axioms JsProof.Test262.SmMethodYield.openIterator
#print axioms JsProof.Test262.SmMethodYield.Open
#print axioms JsProof.Test262.SmMethodYield.opened_iff
#print axioms JsProof.Test262.SmMethodYield.Command
#print axioms JsProof.Test262.SmMethodYield.State
#print axioms JsProof.Test262.SmMethodYield.Body
#print axioms JsProof.Test262.SmMethodYield.make
#print axioms JsProof.Test262.SmMethodYield.host
#print axioms JsProof.Test262.SmMethodYield.send
#print axioms JsProof.Test262.SmMethodYield.yielding
#print axioms JsProof.Test262.SmMethodYield.last
#print axioms JsProof.Test262.SmMethodYield.middle
#print axioms JsProof.Test262.SmMethodYield.body
#print axioms JsProof.Test262.SmMethodYield.next
#print axioms JsProof.Test262.SmMethodYield.Advanced
#print axioms JsProof.Test262.SmMethodYield.next_iff
#print axioms JsProof.Test262.SmMethodYield.Advanced.trace
#print axioms JsProof.Test262.SmMethodYield.fresh
#print axioms JsProof.Test262.SmMethodYield.aResult
#print axioms JsProof.Test262.SmMethodYield.bResult
#print axioms JsProof.Test262.SmMethodYield.aState
#print axioms JsProof.Test262.SmMethodYield.bState
#print axioms JsProof.Test262.SmMethodYield.Starts
#print axioms JsProof.Test262.SmMethodYield.initial
#print axioms JsProof.Test262.SmMethodYield.second
#print axioms JsProof.Test262.SmMethodYield.returned
#print axioms JsProof.Test262.SmMethodYield.sent
#print axioms JsProof.Test262.SmMethodYield.emitted
#print axioms JsProof.Test262.SmMethodYield.History
#print axioms JsProof.Test262.SmMethodYield.Effects
#print axioms JsProof.Test262.SmMethodYield.History.effects
#print axioms JsProof.Test262.SmMethodYield.report
#print axioms JsProof.Test262.SmMethodYield.Reported
#print axioms JsProof.Test262.SmMethodYield.report_iff
#print axioms JsProof.Test262.SmMethodYield.inspect
#print axioms JsProof.Test262.SmMethodYield.Inspected
#print axioms JsProof.Test262.SmMethodYield.inspect_iff
#print axioms JsProof.Test262.SmMethodYield.iterate
#print axioms JsProof.Test262.SmMethodYield.Iterated
#print axioms JsProof.Test262.SmMethodYield.iterate_iff
#print axioms JsProof.Test262.SmMethodYield.proto
#print axioms JsProof.Test262.SmMethodYield.Asked
#print axioms JsProof.Test262.SmMethodYield.proto_iff
#print axioms JsProof.Test262.SmMethodYield.first
#print axioms JsProof.Test262.SmMethodYield.First
#print axioms JsProof.Test262.SmMethodYield.first_iff
#print axioms JsProof.Test262.SmMethodYield.strictBody
#print axioms JsProof.Test262.SmMethodYield.enter
#print axioms JsProof.Test262.SmMethodYield.single
#print axioms JsProof.Test262.SmMethodYield.Single
#print axioms JsProof.Test262.SmMethodYield.strict_result
#print axioms JsProof.Test262.SmMethodYield.single_iff
#print axioms JsProof.Test262.SmMethodYield.readMethod
#print axioms JsProof.Test262.SmMethodYield.refuse
#print axioms JsProof.Test262.SmMethodYield.Refused
#print axioms JsProof.Test262.SmMethodYield.Installed.failed
#print axioms JsProof.Test262.SmMethodYield.refuse_iff
#print axioms JsProof.Test262.SmMethodYield.positive
#print axioms JsProof.Test262.SmMethodYield.Realized
#print axioms JsProof.Test262.SmMethodYield.positive_iff
#print axioms JsProof.Test262.SmMethodYield.approved
#print axioms JsProof.Test262.SmMethodYield.Runs
#print axioms JsProof.Test262.SmMethodYield.approved_iff
#print axioms JsProof.Test262.SmMethodYield.Pass
#print axioms JsProof.Test262.SmMethodYield.verified
#print axioms JsProof.Test262.SmMethodYield.Pass.replay
#print axioms JsProof.Test262.SmMethodYield.Pass.history
