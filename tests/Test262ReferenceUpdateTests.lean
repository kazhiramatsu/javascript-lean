import Test262ReferenceUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceUpdate.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def getter (increment result : String) :=
  "var count=0;Object.defineProperties(this,{x:{value:1},y:{get(){count" ++
  increment ++ ";return 1;}}});assert.sameValue(typeof x,'number','x');" ++
  "assert.sameValue(typeof y,'number','y');assert.sameValue(count," ++ result ++ ");"

theorem counted : test (getter "++" "1") = true := by kernel_rfl

theorem twice : test (getter "++" "2") = false := by kernel_rfl

theorem splitLine : test (getter "/*\n*/++" "1") = false := by kernel_rfl

theorem wrongSuffix : test (getter "++;count++" "1") = false := by kernel_rfl

theorem extra : test (getter "++" "1" ++ "count++;") = false := by kernel_rfl

theorem scalar : test ("var x;if(x!==undefined){throw new Test262Error('a'+(x));}" ++
    "x++;if(x===undefined){throw new Test262Error('b');}") = true := by kernel_rfl

theorem global : test ("if(this.x!==undefined){throw new Test262Error('a'+(this.x));}" ++
    "this.x++;if(x===undefined){throw new Test262Error('b');}") = true := by kernel_rfl

theorem prefixed : test ("var __map={};assert.sameValue(++__map.foo,NaN,'p');" ++
    "if(!('foo' in __map)){throw new Test262Error('b');}") = true := by kernel_rfl

theorem postfixed :
    test "var __map={foo:'bar'};__map.foo++;assert.sameValue(__map.foo,NaN);" = true :=
  by kernel_rfl

theorem bad : test "var __map={foo:'7'};__map.foo++;assert.sameValue(__map.foo,NaN);" =
    false := by kernel_rfl

theorem split : test "var __map={foo:'bar'};__map.foo\n++;assert.sameValue(__map.foo,NaN);" =
    false := by kernel_rfl

end JsProof.Test262.ReferenceUpdate.Tests

#print axioms JsProof.Test262.ReferenceUpdate.World
#print axioms JsProof.Test262.ReferenceUpdate.nan
#print axioms JsProof.Test262.ReferenceUpdate.conversion
#print axioms JsProof.Test262.ReferenceUpdate.arithmetic
#print axioms JsProof.Test262.ReferenceUpdate.lexical
#print axioms JsProof.Test262.ReferenceUpdate.source
#print axioms JsProof.Test262.ReferenceUpdate.slot
#print axioms JsProof.Test262.ReferenceUpdate.member
#print axioms JsProof.Test262.ReferenceUpdate.op
#print axioms JsProof.Test262.ReferenceUpdate.numeric_old
#print axioms JsProof.Test262.ReferenceUpdate.compared
#print axioms JsProof.Test262.ReferenceUpdate.same_update
#print axioms JsProof.Test262.ReferenceUpdate.member_effect
#print axioms JsProof.Test262.ReferenceUpdate.Getter.ctor
#print axioms JsProof.Test262.ReferenceUpdate.Getter.initial
#print axioms JsProof.Test262.ReferenceUpdate.Getter.descriptor
#print axioms JsProof.Test262.ReferenceUpdate.Getter.bag
#print axioms JsProof.Test262.ReferenceUpdate.Getter.argument
#print axioms JsProof.Test262.ReferenceUpdate.Getter.hooks
#print axioms JsProof.Test262.ReferenceUpdate.Getter.apply
#print axioms JsProof.Test262.ReferenceUpdate.Getter.first
#print axioms JsProof.Test262.ReferenceUpdate.Getter.quick
#print axioms JsProof.Test262.ReferenceUpdate.Getter.quick_eq
#print axioms JsProof.Test262.ReferenceUpdate.Getter.adjust_eq
#print axioms JsProof.Test262.ReferenceUpdate.Getter.counter
#print axioms JsProof.Test262.ReferenceUpdate.Getter.exact_counter
#print axioms JsProof.Test262.ReferenceUpdate.Getter.call
#print axioms JsProof.Test262.ReferenceUpdate.Getter.invoke
#print axioms JsProof.Test262.ReferenceUpdate.Getter.valueOf
#print axioms JsProof.Test262.ReferenceUpdate.Getter.observe
#print axioms JsProof.Test262.ReferenceUpdate.Getter.xProp
#print axioms JsProof.Test262.ReferenceUpdate.Getter.yProp
#print axioms JsProof.Test262.ReferenceUpdate.Getter.prepared
#print axioms JsProof.Test262.ReferenceUpdate.Getter.stored
#print axioms JsProof.Test262.ReferenceUpdate.Getter.defines
#print axioms JsProof.Test262.ReferenceUpdate.Getter.descriptors
#print axioms JsProof.Test262.ReferenceUpdate.Getter.getter_effect
#print axioms JsProof.Test262.ReferenceUpdate.Getter.once
#print axioms JsProof.Test262.ReferenceUpdate.Kind
#print axioms JsProof.Test262.ReferenceUpdate.expected
#print axioms JsProof.Test262.ReferenceUpdate.Trace
#print axioms JsProof.Test262.ReferenceUpdate.scalar
#print axioms JsProof.Test262.ReferenceUpdate.withNaN
#print axioms JsProof.Test262.ReferenceUpdate.object
#print axioms JsProof.Test262.ReferenceUpdate.initialized
#print axioms JsProof.Test262.ReferenceUpdate.captured
#print axioms JsProof.Test262.ReferenceUpdate.load
#print axioms JsProof.Test262.ReferenceUpdate.filled
#print axioms JsProof.Test262.ReferenceUpdate.typeof
#print axioms JsProof.Test262.ReferenceUpdate.run
#print axioms JsProof.Test262.ReferenceUpdate.afterMap
#print axioms JsProof.Test262.ReferenceUpdate.final
#print axioms JsProof.Test262.ReferenceUpdate.lookup
#print axioms JsProof.Test262.ReferenceUpdate.scalar_effect
#print axioms JsProof.Test262.ReferenceUpdate.evaluated
#print axioms JsProof.Test262.ReferenceUpdate.Tokens
#print axioms JsProof.Test262.ReferenceUpdate.lex
#print axioms JsProof.Test262.ReferenceUpdate.Program
#print axioms JsProof.Test262.ReferenceUpdate.Read.assertion
#print axioms JsProof.Test262.ReferenceUpdate.Read.probe
#print axioms JsProof.Test262.ReferenceUpdate.Read.post
#print axioms JsProof.Test262.ReferenceUpdate.Read.scalar
#print axioms JsProof.Test262.ReferenceUpdate.Read.member
#print axioms JsProof.Test262.ReferenceUpdate.Read.update
#print axioms JsProof.Test262.ReferenceUpdate.Read.object
#print axioms JsProof.Test262.ReferenceUpdate.Read.map
#print axioms JsProof.Test262.ReferenceUpdate.Read.typeof
#print axioms JsProof.Test262.ReferenceUpdate.Read.getter
#print axioms JsProof.Test262.ReferenceUpdate.Read.script
#print axioms JsProof.Test262.ReferenceUpdate.parse
#print axioms JsProof.Test262.ReferenceUpdate.parse_iff
#print axioms JsProof.Test262.ReferenceUpdate.check
#print axioms JsProof.Test262.ReferenceUpdate.Passed
#print axioms JsProof.Test262.ReferenceUpdate.check_iff
#print axioms JsProof.Test262.ReferenceUpdate.map_target
#print axioms JsProof.Test262.ReferenceUpdate.getter_target
#print axioms JsProof.Test262.ReferenceUpdate.Pass
#print axioms JsProof.Test262.ReferenceUpdate.pass_both
#print axioms JsProof.Test262.ReferenceUpdate.replay
#print axioms JsProof.Test262.ReferenceUpdate.Tests.counted
#print axioms JsProof.Test262.ReferenceUpdate.Tests.twice
#print axioms JsProof.Test262.ReferenceUpdate.Tests.splitLine
#print axioms JsProof.Test262.ReferenceUpdate.Tests.wrongSuffix
#print axioms JsProof.Test262.ReferenceUpdate.Tests.extra
#print axioms JsProof.Test262.ReferenceUpdate.Tests.scalar
#print axioms JsProof.Test262.ReferenceUpdate.Tests.global
#print axioms JsProof.Test262.ReferenceUpdate.Tests.prefixed
#print axioms JsProof.Test262.ReferenceUpdate.Tests.postfixed
#print axioms JsProof.Test262.ReferenceUpdate.Tests.bad
#print axioms JsProof.Test262.ReferenceUpdate.Tests.split
