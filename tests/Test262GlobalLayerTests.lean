import Test262GlobalLayer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalLayer.Tests

open JsProof.Values


def inspect (mode : Option Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect none "let Array;assert.sameValue(Array,undefined);assert.sameValue(typeof this.Array,'function');let descriptor=Object.getOwnPropertyDescriptor(this,\"Array\");assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);assert.sameValue(descriptor.writable,true);" = some true := by kernel_rfl
example : inspect (some false) "let test262let;delete test262let;test262let;const test262const=null;delete test262const;test262const;class test262class {}delete test262class;test262class;" = some true := by kernel_rfl
example : inspect none "let test262let=3;test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);const test262const=9;assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);class test262class {}test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some true := by kernel_rfl
example : inspect (some false) "$262.evalScript(\"let test262let;\");delete test262let;test262let;$262.evalScript(\"const test262const=null;\");delete test262const;test262const;$262.evalScript(\"class test262class {}\");delete test262class;test262class;" = some true := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let=3;\");test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some true := by kernel_rfl
example : inspect none "let Array;assert.sameValue(Array,undefined);assert.sameValue(typeof this.Array,'function');let descriptor=Object.getOwnPropertyDescriptor(this,\"Array\");assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,true);assert.sameValue(descriptor.writable,true);" = none := by kernel_rfl
example : inspect none "const Array;assert.sameValue(Array,undefined);assert.sameValue(typeof this.Array,'function');let descriptor=Object.getOwnPropertyDescriptor(this,\"Array\");assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);assert.sameValue(descriptor.writable,true);" = none := by kernel_rfl
example : inspect none "let test262let;delete test262let;test262let;const test262const=null;delete test262const;test262const;class test262class {}delete test262class;test262class;" = some false := by kernel_rfl
example : inspect (some true) "$262.evalScript(\"let test262let;\");delete test262let;test262let;$262.evalScript(\"const test262const=null;\");delete test262const;test262const;$262.evalScript(\"class test262class {}\");delete test262class;test262class;" = some false := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let=3;\");test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}show();\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = none := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let=3; let q;\");test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = none := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let\\u003d3;\");test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some true := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let=3;\\uDFFF\");test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = none := by kernel_rfl
example : inspect none "let test262let=3;test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);const test262const=9;assert.throws(ReferenceError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);class test262class {}test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = none := by kernel_rfl
example : inspect none "let test262let=3;test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);const test262const=9;assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,10);assert.sameValue(this.hasOwnProperty('test262const'),false);class test262class {}test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some false := by kernel_rfl
example : inspect none "Object.preventExtensions(this);$262.evalScript(\"let test262let=3;\");test262let=8;assert.sameValue(test262let,3);assert.sameValue(this.hasOwnProperty('test262let'),false);$262.evalScript(\"const test262const=9;\");assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);$262.evalScript(\"class test262class {}\");test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some false := by kernel_rfl
example : inspect none "let test262let=3;test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);const test262const=9;assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);class test262class {}test262class=12;assert.sameValue(test262class,9);assert.sameValue(this.hasOwnProperty('test262class'),false);" = some false := by kernel_rfl
example : inspect (some false) "$262.evalScript(\"let test262let;\");delete this.test262let;test262let;$262.evalScript(\"const test262const=null;\");delete test262const;test262const;$262.evalScript(\"class test262class {}\");delete test262class;test262class;" = none := by kernel_rfl
example : inspect none "let test262let=3;test262let=8;assert.sameValue(test262let,8);assert.sameValue(this.hasOwnProperty('test262let'),false);const test262const=9;assert.throws(TypeError,function(){test262const=10;},'immutable');assert.sameValue(test262const,9);assert.sameValue(this.hasOwnProperty('test262const'),false);class test262class {}test262class=12;assert.sameValue(test262class,12);assert.sameValue(this.hasOwnProperty('test262class'),false);var stolen;" = none := by kernel_rfl

end JsProof.Test262.GlobalLayer.Tests

#print axioms JsProof.Test262.GlobalLayer.V
#print axioms JsProof.Test262.GlobalLayer.restricted
#print axioms JsProof.Test262.GlobalLayer.allowed
#print axioms JsProof.Test262.GlobalLayer.room
#print axioms JsProof.Test262.GlobalLayer.pending
#print axioms JsProof.Test262.GlobalLayer.installed
#print axioms JsProof.Test262.GlobalLayer.reserve
#print axioms JsProof.Test262.GlobalLayer.ready
#print axioms JsProof.Test262.GlobalLayer.reserve_iff
#print axioms JsProof.Test262.GlobalLayer.started
#print axioms JsProof.Test262.GlobalLayer.write
#print axioms JsProof.Test262.GlobalLayer.erase
#print axioms JsProof.Test262.GlobalLayer.replace
#print axioms JsProof.Test262.GlobalLayer.blocked
#print axioms JsProof.Test262.GlobalLayer.cannot_remove
#print axioms JsProof.Test262.GlobalLayer.a
#print axioms JsProof.Test262.GlobalLayer.b
#print axioms JsProof.Test262.GlobalLayer.c
#print axioms JsProof.Test262.GlobalLayer.ctor
#print axioms JsProof.Test262.GlobalLayer.initial
#print axioms JsProof.Test262.GlobalLayer.create
#print axioms JsProof.Test262.GlobalLayer.classValue
#print axioms JsProof.Test262.GlobalLayer.ClassBorn
#print axioms JsProof.Test262.GlobalLayer.created
#print axioms JsProof.Test262.GlobalLayer.Body
#print axioms JsProof.Test262.GlobalLayer.Body.values
#print axioms JsProof.Test262.GlobalLayer.Body.start
#print axioms JsProof.Test262.GlobalLayer.endOf
#print axioms JsProof.Test262.GlobalLayer.entry
#print axioms JsProof.Test262.GlobalLayer.reserveAll
#print axioms JsProof.Test262.GlobalLayer.call
#print axioms JsProof.Test262.GlobalLayer.beforeA
#print axioms JsProof.Test262.GlobalLayer.afterA
#print axioms JsProof.Test262.GlobalLayer.beforeB
#print axioms JsProof.Test262.GlobalLayer.afterB
#print axioms JsProof.Test262.GlobalLayer.beforeC
#print axioms JsProof.Test262.GlobalLayer.finish
#print axioms JsProof.Test262.GlobalLayer.LetDone
#print axioms JsProof.Test262.GlobalLayer.ConstDone
#print axioms JsProof.Test262.GlobalLayer.ClassDone
#print axioms JsProof.Test262.GlobalLayer.Complete
#print axioms JsProof.Test262.GlobalLayer.elimination
#print axioms JsProof.Test262.GlobalLayer.assignments
#print axioms JsProof.Test262.GlobalLayer.arrayKey
#print axioms JsProof.Test262.GlobalLayer.other
#print axioms JsProof.Test262.GlobalLayer.arrayDescriptor
#print axioms JsProof.Test262.GlobalLayer.realm
#print axioms JsProof.Test262.GlobalLayer.arrayHeap
#print axioms JsProof.Test262.GlobalLayer.Callable
#print axioms JsProof.Test262.GlobalLayer.EachRead
#print axioms JsProof.Test262.GlobalLayer.ArrayShadow
#print axioms JsProof.Test262.GlobalLayer.arrayShadow
#print axioms JsProof.Test262.GlobalLayer.Reader
#print axioms JsProof.Test262.GlobalLayer.lex
#print axioms JsProof.Test262.GlobalLayer.payload
#print axioms JsProof.Test262.GlobalLayer.inside
#print axioms JsProof.Test262.GlobalLayer.entered
#print axioms JsProof.Test262.GlobalLayer.declaration
#print axioms JsProof.Test262.GlobalLayer.fixed
#print axioms JsProof.Test262.GlobalLayer.piece
#print axioms JsProof.Test262.GlobalLayer.literal
#print axioms JsProof.Test262.GlobalLayer.same
#print axioms JsProof.Test262.GlobalLayer.caught
#print axioms JsProof.Test262.GlobalLayer.closed
#print axioms JsProof.Test262.GlobalLayer.prevent
#print axioms JsProof.Test262.GlobalLayer.complete
#print axioms JsProof.Test262.GlobalLayer.Program
#print axioms JsProof.Test262.GlobalLayer.approved
#print axioms JsProof.Test262.GlobalLayer.required
#print axioms JsProof.Test262.GlobalLayer.Observed
#print axioms JsProof.Test262.GlobalLayer.evaluated
#print axioms JsProof.Test262.GlobalLayer.flag
#print axioms JsProof.Test262.GlobalLayer.shadow
#print axioms JsProof.Test262.GlobalLayer.deleted
#print axioms JsProof.Test262.GlobalLayer.classHead
#print axioms JsProof.Test262.GlobalLayer.errors
#print axioms JsProof.Test262.GlobalLayer.absent
#print axioms JsProof.Test262.GlobalLayer.init
#print axioms JsProof.Test262.GlobalLayer.writes
#print axioms JsProof.Test262.GlobalLayer.parse
#print axioms JsProof.Test262.GlobalLayer.Pass
#print axioms JsProof.Test262.GlobalLayer.verified
#print axioms JsProof.Test262.GlobalLayer.Pass.replay
