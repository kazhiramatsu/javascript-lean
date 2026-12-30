import Test262OperatorReference
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorReference.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Term.ref.holds (.symbol 4095) = true := by kernel_rfl
example : Check.matchesValue (.symbol 4095) ⟨.ref,true,[]⟩ = false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some true := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(sym,true,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (!sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(false,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw\nnew Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = none := by kernel_rfl
example : inspect "var sym = String();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = none := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,true,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');}" = some false := by kernel_rfl
example : inspect "var sym = Symbol();assert.sameValue(!sym,false,'negative');assert.sameValue(!!sym,true,'positive');if (!sym) {throw new Test262Error('arm one');} else if (sym) {assert(true,'taken');} else {throw new Test262Error('arm three');} ;" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop.toString()];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};prop[base];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new TypeError('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={valueOf:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw/*\n*/new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=false;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){var base=null;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert.throws(TypeError,function(){var base=undefined;var prop={toString:function(){throw new Test262Error('not reached');}};base[prop];});assert(false);" = none := by kernel_rfl

end JsProof.Test262.OperatorReference.Tests

#print axioms JsProof.Test262.OperatorReference.lex
#print axioms JsProof.Test262.OperatorReference.lexed
#print axioms JsProof.Test262.OperatorReference.Term
#print axioms JsProof.Test262.OperatorReference.Check
#print axioms JsProof.Test262.OperatorReference.Branch
#print axioms JsProof.Test262.OperatorReference.Base
#print axioms JsProof.Test262.OperatorReference.Read
#print axioms JsProof.Test262.OperatorReference.Program
#print axioms JsProof.Test262.OperatorReference.Decode.take
#print axioms JsProof.Test262.OperatorReference.Decode.term
#print axioms JsProof.Test262.OperatorReference.Decode.boolean
#print axioms JsProof.Test262.OperatorReference.Decode.check
#print axioms JsProof.Test262.OperatorReference.Decode.failure
#print axioms JsProof.Test262.OperatorReference.Decode.symbol
#print axioms JsProof.Test262.OperatorReference.Decode.read
#print axioms JsProof.Test262.OperatorReference.parse
#print axioms JsProof.Test262.OperatorReference.V
#print axioms JsProof.Test262.OperatorReference.Term.eval
#print axioms JsProof.Test262.OperatorReference.Term.holds
#print axioms JsProof.Test262.OperatorReference.Check.matchesValue
#print axioms JsProof.Test262.OperatorReference.Exit
#print axioms JsProof.Test262.OperatorReference.run
#print axioms JsProof.Test262.OperatorReference.Conditions
#print axioms JsProof.Test262.OperatorReference.run_iff
#print axioms JsProof.Test262.OperatorReference.symbol_truth
#print axioms JsProof.Test262.OperatorReference.same_assertion
#print axioms JsProof.Test262.OperatorReference.same_test
#print axioms JsProof.Test262.OperatorReference.independent
#print axioms JsProof.Test262.OperatorReference.Conforms
#print axioms JsProof.Test262.OperatorReference.conforms_iff
#print axioms JsProof.Test262.OperatorReference.Obj
#print axioms JsProof.Test262.OperatorReference.Base.value
#print axioms JsProof.Test262.OperatorReference.readAt
#print axioms JsProof.Test262.OperatorReference.before_key
#print axioms JsProof.Test262.OperatorReference.abrupt_index
#print axioms JsProof.Test262.OperatorReference.abrupt_base
#print axioms JsProof.Test262.OperatorReference.constant
#print axioms JsProof.Test262.OperatorReference.Access
#print axioms JsProof.Test262.OperatorReference.catches
#print axioms JsProof.Test262.OperatorReference.ownKey
#print axioms JsProof.Test262.OperatorReference.poisonObject
#print axioms JsProof.Test262.OperatorReference.poison_skipped
#print axioms JsProof.Test262.OperatorReference.approved
#print axioms JsProof.Test262.OperatorReference.Runs
#print axioms JsProof.Test262.OperatorReference.approved_iff
#print axioms JsProof.Test262.OperatorReference.Pass
#print axioms JsProof.Test262.OperatorReference.verified
#print axioms JsProof.Test262.OperatorReference.Pass.replay
