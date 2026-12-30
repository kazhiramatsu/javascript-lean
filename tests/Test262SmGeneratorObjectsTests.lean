import Test262SmGeneratorObjects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGeneratorObjects.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example (n k : Nat) (v : Datum) (args : Args) : Matrix n k v args := rejected_all n k v args
example (n : Nat) (m : GeneratorMeta.Method) (v) :
    (first n).receiverError m (.object 15) v = none :=
  no_error_on_start _ (started n).2.2.1 m v
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = some true := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,0);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = some false := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Iterator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = some false := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,false);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = some false := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.next.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = none := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield 8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(iter);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = none := by kernel_rfl
example : inspect "function TestGeneratorObject(){function *g(){yield 3;}var iter=g();assert.sameValue(Object.getPrototypeOf(iter),g.prototype);assert.sameValue(iter instanceof g,true);assert.sameValue(String(iter),'[object Generator]');assert.compareArray(Object.getOwnPropertyNames(iter),[]);assert.notSameValue(g(),iter);}TestGeneratorObject();function TestGeneratorObjectMethods(){function *g(){yield\n8;}var iter=g();assert.sameValue(iter.next.length,1);assert.sameValue(iter.return.length,1);assert.sameValue(iter.throw.length,1);function TestNonGenerator(non_generator){assert.throws(TypeError,function(){iter.next.call(non_generator);});assert.throws(TypeError,function(){iter.next.call(non_generator, 3);});assert.throws(TypeError,function(){iter.return.call(non_generator, 6);});assert.throws(TypeError,function(){iter.throw.call(non_generator, 9);});assert.throws(TypeError,function(){iter.close.call(non_generator);});}TestNonGenerator(0);TestNonGenerator({});TestNonGenerator(function(){});TestNonGenerator(g);TestNonGenerator(g.prototype);}TestGeneratorObjectMethods();" = none := by kernel_rfl

end JsProof.Test262.SmGeneratorObjects.Tests

#print axioms JsProof.Test262.SmGeneratorObjects.base
#print axioms JsProof.Test262.SmGeneratorObjects.code
#print axioms JsProof.Test262.SmGeneratorObjects.frame
#print axioms JsProof.Test262.SmGeneratorObjects.defined
#print axioms JsProof.Test262.SmGeneratorObjects.first
#print axioms JsProof.Test262.SmGeneratorObjects.emptyNames
#print axioms JsProof.Test262.SmGeneratorObjects.compared
#print axioms JsProof.Test262.SmGeneratorObjects.second
#print axioms JsProof.Test262.SmGeneratorObjects.started
#print axioms JsProof.Test262.SmGeneratorObjects.names_empty
#print axioms JsProof.Test262.SmGeneratorObjects.noAccess
#print axioms JsProof.Test262.SmGeneratorObjects.tagging
#print axioms JsProof.Test262.SmGeneratorObjects.convert
#print axioms JsProof.Test262.SmGeneratorObjects.rendered
#print axioms JsProof.Test262.SmGeneratorObjects.inherited_tag
#print axioms JsProof.Test262.SmGeneratorObjects.methods
#print axioms JsProof.Test262.SmGeneratorObjects.literal
#print axioms JsProof.Test262.SmGeneratorObjects.ordinary
#print axioms JsProof.Test262.SmGeneratorObjects.methods_started
#print axioms JsProof.Test262.SmGeneratorObjects.Lookup
#print axioms JsProof.Test262.SmGeneratorObjects.Rejection
#print axioms JsProof.Test262.SmGeneratorObjects.rejected
#print axioms JsProof.Test262.SmGeneratorObjects.no_error_on_start
#print axioms JsProof.Test262.SmGeneratorObjects.NoClose
#print axioms JsProof.Test262.SmGeneratorObjects.Ready
#print axioms JsProof.Test262.SmGeneratorObjects.noClose_at
#print axioms JsProof.Test262.SmGeneratorObjects.lookup_at
#print axioms JsProof.Test262.SmGeneratorObjects.snapshot
#print axioms JsProof.Test262.SmGeneratorObjects.layout
#print axioms JsProof.Test262.SmGeneratorObjects.ready
#print axioms JsProof.Test262.SmGeneratorObjects.Args
#print axioms JsProof.Test262.SmGeneratorObjects.Row
#print axioms JsProof.Test262.SmGeneratorObjects.row
#print axioms JsProof.Test262.SmGeneratorObjects.Matrix
#print axioms JsProof.Test262.SmGeneratorObjects.rejected_all
#print axioms JsProof.Test262.SmGeneratorObjects.lex
#print axioms JsProof.Test262.SmGeneratorObjects.Program
#print axioms JsProof.Test262.SmGeneratorObjects.small
#print axioms JsProof.Test262.SmGeneratorObjects.generator
#print axioms JsProof.Test262.SmGeneratorObjects.assertion
#print axioms JsProof.Test262.SmGeneratorObjects.same
#print axioms JsProof.Test262.SmGeneratorObjects.observed
#print axioms JsProof.Test262.SmGeneratorObjects.member
#print axioms JsProof.Test262.SmGeneratorObjects.closeCall
#print axioms JsProof.Test262.SmGeneratorObjects.withArgument
#print axioms JsProof.Test262.SmGeneratorObjects.testWith
#print axioms JsProof.Test262.SmGeneratorObjects.parse
#print axioms JsProof.Test262.SmGeneratorObjects.approved
#print axioms JsProof.Test262.SmGeneratorObjects.Length
#print axioms JsProof.Test262.SmGeneratorObjects.Runs
#print axioms JsProof.Test262.SmGeneratorObjects.length_one
#print axioms JsProof.Test262.SmGeneratorObjects.approved_iff
#print axioms JsProof.Test262.SmGeneratorObjects.Pass
#print axioms JsProof.Test262.SmGeneratorObjects.verified
#print axioms JsProof.Test262.SmGeneratorObjects.Pass.replay
