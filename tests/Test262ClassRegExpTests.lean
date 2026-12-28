import Test262ClassRegExp
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassRegExp
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassRegExp.links
#print axioms JsProof.Test262.ClassRegExp.primitive_pattern
#print axioms JsProof.Test262.ClassRegExp.empty_flags
#print axioms JsProof.Test262.ClassRegExp.created
#print axioms JsProof.Test262.ClassRegExp.called
#print axioms JsProof.Test262.ClassRegExp.probed
#print axioms JsProof.Test262.ClassRegExp.steps
#print axioms JsProof.Test262.ClassRegExp.satisfied
#print axioms JsProof.Test262.ClassRegExp.accept_sound
#print axioms JsProof.Test262.ClassRegExp.passBoth
#print axioms JsProof.Test262.ClassRegExp.lexAll
#print axioms JsProof.Test262.ClassRegExp.parse
#print axioms JsProof.Test262.ClassRegExp.Program.both
#print axioms JsProof.Test262.ClassRegExp.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem number : accepted "class Match extends RegExp{}var rx=new Match(51);assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = true :=
  by kernel_rfl

theorem optional : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:false,configurable:false,});" Program.helpers = true :=
  by kernel_rfl

theorem no_match : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('3');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:false,configurable:false,});" Program.helpers = true :=
  by kernel_rfl

theorem only_prefix : accepted "class Match extends RegExp{}var rx=new Match('a8?');assert.sameValue(rx.test('a'),true);" Program.both = true :=
  by kernel_rfl

theorem wrong_method : accepted "class Match extends RegExp{}var rx=new Match(51);assert.sameValue(rx.exec('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = false :=
  by kernel_rfl

theorem wrong_result : accepted "class Match extends RegExp{}var rx=new Match(51);assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),true);" Program.both = false :=
  by kernel_rfl

theorem wrong_owner : accepted "class Match extends RegExp{}var rx=new Match(51);assert.sameValue(rt.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = false :=
  by kernel_rfl

theorem slash_injection : accepted "class Match extends RegExp{}var rx=new Match('51/g');assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = false :=
  by kernel_rfl

theorem unknown : accepted "class Match extends RegExp{}var rx=new Match('(');assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = false :=
  by kernel_rfl

theorem detached : accepted "class Match extends RegExp{}var rx=new Match('x3?');other.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:false,configurable:false,});" Program.helpers = false :=
  by kernel_rfl

theorem bad_flag : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:false,enumerable:false,configurable:false,});" Program.helpers = false :=
  by kernel_rfl

theorem wrong_value : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:1,writable:true,enumerable:false,configurable:false,});" Program.helpers = false :=
  by kernel_rfl

theorem bad_enumerable : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:true,configurable:false,});" Program.helpers = false :=
  by kernel_rfl

theorem wrong_zero : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:-0,writable:true,enumerable:false,configurable:false,});" Program.helpers = false :=
  by kernel_rfl

theorem missing_helper : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:false,configurable:false,});" Program.both = false :=
  by kernel_rfl

theorem extra_helper : accepted "class Match extends RegExp{}var rx=new Match(51);assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.helpers = false :=
  by kernel_rfl

theorem builtin_shadow : accepted "class Number extends RegExp{}var rx=new Number(51);assert.sameValue(rx.test('x51'),true);assert.sameValue(rx.test('5'),false);" Program.both = false :=
  by kernel_rfl

theorem excess : accepted "class Match extends RegExp{}var rx=new Match('x3?');rx.exec('x');verifyProperty(rx,'lastIndex',{value:0,writable:true,enumerable:false,configurable:false,});;" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.ClassRegExp
