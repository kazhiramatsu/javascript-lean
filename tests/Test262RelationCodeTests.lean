import Test262RelationCode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationCode.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def pair := "var x=Function('this.name=1;');x.prototype.name='v';var y;y=new x;x.prototype=null;try{y instanceof x;throw new Test262Error('no throw');}catch(e){if(!(e instanceof TypeError)){throw new Test262Error('bad');}}"
def conjunction := "if((y.constructor!==x)||(y.name!=='v')){throw new Test262Error('snapshot');}"
def changed := "var x=Function('this.prop=1;');x.prototype.name='v';var y;y=new x;x.prototype=null;"

theorem badPrototype : test pair = true := by kernel_rfl
theorem inheritedName : test (changed ++ conjunction) = true := by kernel_rfl
theorem ownName : test (pair ++ conjunction) = false := by kernel_rfl
theorem neitherConjunctionNorShortcut :
    test (changed ++ "if((y.constructor!==x)&&(y.name!=='v')){throw new Test262Error('both');}") = false := by kernel_rfl
theorem concatenation :
    test "if(eval(\"'MAX_VALUE'\\u0009inNumber\")!==true){throw new Test262Error('boundary');}" = false := by kernel_rfl
theorem decoded :
    test "if(eval(\"'MAX_VALUE'\\u0009in\\u2028Number\")!==true){throw new Test262Error('spaces');}" = true := by kernel_rfl
theorem leadingNbsp :
    test "if(eval('\\u00A0({}) \\ninstanceof\\u2029Number')!==false){throw new Test262Error('spaces');}" = true := by kernel_rfl
theorem trailingPayload :
    test "if(eval('({}) instanceof Object;0')!==true){throw new Test262Error('tail');}" = false := by kernel_rfl
theorem hoisted :
    test "var y=Function('name','this.name=name;');if((x instanceof y)!==false){throw new Test262Error('later');}var x;" = true := by kernel_rfl
theorem formalPayload :
    test "var x=Function('name=1','this.name=name;');if(1 instanceof x){throw new Test262Error('arg');}" = false := by kernel_rfl
theorem bodyPayload :
    test "var x=Function('this.prop=1;this.name=0;');if(1 instanceof x){throw new Test262Error('body');}" = false := by kernel_rfl
theorem parentChange :
    test "var x=new Function;var y;y={};if(y instanceof x){throw new Test262Error('first');}x.prototype=Object.prototype;if(!(y instanceof x)){throw new Test262Error('last');}" = true := by kernel_rfl

end JsProof.Test262.RelationCode.Tests

#print axioms JsProof.Test262.RelationCode.Tokens
#print axioms JsProof.Test262.RelationCode.Token
#print axioms JsProof.Test262.RelationCode.scan
#print axioms JsProof.Test262.RelationCode.lex
#print axioms JsProof.Test262.RelationCode.Probe
#print axioms JsProof.Test262.RelationCode.Creation
#print axioms JsProof.Test262.RelationCode.Change
#print axioms JsProof.Test262.RelationCode.Op
#print axioms JsProof.Test262.RelationCode.Factory
#print axioms JsProof.Test262.RelationCode.Program
#print axioms JsProof.Test262.RelationCode.Inner.space
#print axioms JsProof.Test262.RelationCode.Inner.skip
#print axioms JsProof.Test262.RelationCode.Inner.whitespace
#print axioms JsProof.Test262.RelationCode.Inner.literalKey
#print axioms JsProof.Test262.RelationCode.Inner.start
#print axioms JsProof.Test262.RelationCode.Inner.separator
#print axioms JsProof.Test262.RelationCode.Inner.op
#print axioms JsProof.Test262.RelationCode.Inner.name
#print axioms JsProof.Test262.RelationCode.Inner.parseEval
#print axioms JsProof.Test262.RelationCode.Inner.parseEval_iff
#print axioms JsProof.Test262.RelationCode.Inner.endBody
#print axioms JsProof.Test262.RelationCode.Inner.parseBody
#print axioms JsProof.Test262.RelationCode.Inner.compile
#print axioms JsProof.Test262.RelationCode.Read.evalProbe
#print axioms JsProof.Test262.RelationCode.Read.repeated
#print axioms JsProof.Test262.RelationCode.Read.creation
#print axioms JsProof.Test262.RelationCode.Read.declare
#print axioms JsProof.Test262.RelationCode.Read.both
#print axioms JsProof.Test262.RelationCode.Read.change
#print axioms JsProof.Test262.RelationCode.Read.inert
#print axioms JsProof.Test262.RelationCode.Read.existing
#print axioms JsProof.Test262.RelationCode.Read.step
#print axioms JsProof.Test262.RelationCode.Read.steps
#print axioms JsProof.Test262.RelationCode.Read.endsWithCheck
#print axioms JsProof.Test262.RelationCode.Read.factory
#print axioms JsProof.Test262.RelationCode.parse
#print axioms JsProof.Test262.RelationCode.hoist
#print axioms JsProof.Test262.RelationCode.prepared
#print axioms JsProof.Test262.RelationCode.construct
#print axioms JsProof.Test262.RelationCode.Built
#print axioms JsProof.Test262.RelationCode.construct_iff
#print axioms JsProof.Test262.RelationCode.objectAt
#print axioms JsProof.Test262.RelationCode.protoAt
#print axioms JsProof.Test262.RelationCode.Built.fresh
#print axioms JsProof.Test262.RelationCode.edit
#print axioms JsProof.Test262.RelationCode.Changed
#print axioms JsProof.Test262.RelationCode.edit_iff
#print axioms JsProof.Test262.RelationCode.replacement
#print axioms JsProof.Test262.RelationCode.eval
#print axioms JsProof.Test262.RelationCode.Evaluated
#print axioms JsProof.Test262.RelationCode.eval_iff
#print axioms JsProof.Test262.RelationCode.inspect
#print axioms JsProof.Test262.RelationCode.inspect_iff
#print axioms JsProof.Test262.RelationCode.both
#print axioms JsProof.Test262.RelationCode.Compared
#print axioms JsProof.Test262.RelationCode.both_iff
#print axioms JsProof.Test262.RelationCode.execute
#print axioms JsProof.Test262.RelationCode.Executed
#print axioms JsProof.Test262.RelationCode.exec_iff
#print axioms JsProof.Test262.RelationCode.run
#print axioms JsProof.Test262.RelationCode.Runs
#print axioms JsProof.Test262.RelationCode.run_iff
#print axioms JsProof.Test262.RelationCode.Runs.each
#print axioms JsProof.Test262.RelationCode.Runs.steps
#print axioms JsProof.Test262.RelationCode.invalid_prototype
#print axioms JsProof.Test262.RelationCode.succeeds
#print axioms JsProof.Test262.RelationCode.check
#print axioms JsProof.Test262.RelationCode.Effects
#print axioms JsProof.Test262.RelationCode.succeeds_iff
#print axioms JsProof.Test262.RelationCode.check_iff
#print axioms JsProof.Test262.RelationCode.Pass
#print axioms JsProof.Test262.RelationCode.pass_both
#print axioms JsProof.Test262.RelationCode.replay
#print axioms JsProof.Test262.RelationCode.Tests.badPrototype
#print axioms JsProof.Test262.RelationCode.Tests.inheritedName
#print axioms JsProof.Test262.RelationCode.Tests.ownName
#print axioms JsProof.Test262.RelationCode.Tests.neitherConjunctionNorShortcut
#print axioms JsProof.Test262.RelationCode.Tests.concatenation
#print axioms JsProof.Test262.RelationCode.Tests.decoded
#print axioms JsProof.Test262.RelationCode.Tests.leadingNbsp
#print axioms JsProof.Test262.RelationCode.Tests.trailingPayload
#print axioms JsProof.Test262.RelationCode.Tests.hoisted
#print axioms JsProof.Test262.RelationCode.Tests.formalPayload
#print axioms JsProof.Test262.RelationCode.Tests.bodyPayload
#print axioms JsProof.Test262.RelationCode.Tests.parentChange
