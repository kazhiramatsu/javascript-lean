import Test262BigIntWidth
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BigIntWidth.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem global : accepted "var BigInt=0;assert.sameValue(BigInt.asIntN(3,10n),2n);" = false := by kernel_rfl

theorem constructor_name : accepted "function stop(){throw new Test262Error();}function TypeError(){}assert.sameValue(BigInt.asIntN(3,10n),2n);" = false := by kernel_rfl

theorem duplicate : accepted "function stop(){throw new Test262Error();}function stop(){}assert.sameValue(BigInt.asIntN(3,10n),2n);" = false := by kernel_rfl

theorem missing_constructor : accepted "assert.throws(Mine,function(){BigInt.asIntN(3,{valueOf:function(){throw new Mine();}});});" = false := by kernel_rfl

theorem unbound : accepted "assert.sameValue(BigInt.asIntN(unknown,1n),0n);" = false := by kernel_rfl

theorem shadow : accepted "var arguments=0;var left={valueOf(){assert.sameValue(arguments,0);arguments++;return 0;}};var right={valueOf(){assert.sameValue(arguments,1);arguments++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,2);" = false := by kernel_rfl

theorem scope : accepted "var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);other++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,2);" = false := by kernel_rfl

theorem uncounted : accepted "var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,2);" = false := by kernel_rfl

theorem line_postfix : accepted "var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks/*\n*/++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,2);" = false := by kernel_rfl

theorem bad_operator : accepted "assert.sameValue(BigInt.asInt(3,10n),2n);" = false := by kernel_rfl

theorem bad_arity : accepted "assert.sameValue(BigInt.asIntN(3,10n,1),2n);" = false := by kernel_rfl

theorem method_duplicate : accepted "assert.sameValue(BigInt.asIntN(3,{valueOf:null,valueOf:null}),1n);" = false := by kernel_rfl

theorem accessor : accepted "assert.sameValue(BigInt.asIntN(3,{get valueOf(){return 1n;}}),1n);" = false := by kernel_rfl

theorem unknown_return : accepted "assert.sameValue(BigInt.asIntN(3,{valueOf:function(){return other;}}),1n);" = false := by kernel_rfl

theorem return_line : accepted "assert.sameValue(BigInt.asIntN(3,{valueOf:function(){return/*\n*/1n;}}),1n);" = false := by kernel_rfl

theorem throw_line : accepted "function stop(){throw new Test262Error();}function Mine(){}assert.throws(Mine,function(){BigInt.asIntN(3,{valueOf:function(){throw\nnew Mine();}});});" = false := by kernel_rfl

theorem unknown_symbol : accepted "assert.sameValue(BigInt.asIntN(3,{[Symbol.iterator]:function(){return 1n;}}),1n);" = false := by kernel_rfl

theorem unknown_function : accepted "assert.sameValue(BigInt.asIntN(3,{valueOf:other}),1n);" = false := by kernel_rfl

theorem extra : accepted "assert.sameValue(BigInt.asIntN(3,10n),2n);delete BigInt.asIntN;" = false := by kernel_rfl

theorem name_only : accepted "assert.sameValue(typeof BigInt,'function');" = false := by kernel_rfl

theorem no_assert : accepted "var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);" = false := by kernel_rfl

theorem hole : accepted "assert.sameValue(BigInt.asIntN(3,[,]),0n);" = false := by kernel_rfl

theorem unbound_receiver : accepted "assert.sameValue(other.asIntN(3,10n),2n);" = false := by kernel_rfl

theorem late : accepted "BigInt.asIntN(left,right);var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};assert.sameValue(ticks,2);" = false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Boundary

#print axioms JsProof.Test262.BigIntWidth.Boundary.global
#print axioms JsProof.Test262.BigIntWidth.Boundary.constructor_name
#print axioms JsProof.Test262.BigIntWidth.Boundary.duplicate
#print axioms JsProof.Test262.BigIntWidth.Boundary.missing_constructor
#print axioms JsProof.Test262.BigIntWidth.Boundary.unbound
#print axioms JsProof.Test262.BigIntWidth.Boundary.shadow
#print axioms JsProof.Test262.BigIntWidth.Boundary.scope
#print axioms JsProof.Test262.BigIntWidth.Boundary.uncounted
#print axioms JsProof.Test262.BigIntWidth.Boundary.line_postfix
#print axioms JsProof.Test262.BigIntWidth.Boundary.bad_operator
#print axioms JsProof.Test262.BigIntWidth.Boundary.bad_arity
#print axioms JsProof.Test262.BigIntWidth.Boundary.method_duplicate
#print axioms JsProof.Test262.BigIntWidth.Boundary.accessor
#print axioms JsProof.Test262.BigIntWidth.Boundary.unknown_return
#print axioms JsProof.Test262.BigIntWidth.Boundary.return_line
#print axioms JsProof.Test262.BigIntWidth.Boundary.throw_line
#print axioms JsProof.Test262.BigIntWidth.Boundary.unknown_symbol
#print axioms JsProof.Test262.BigIntWidth.Boundary.unknown_function
#print axioms JsProof.Test262.BigIntWidth.Boundary.extra
#print axioms JsProof.Test262.BigIntWidth.Boundary.name_only
#print axioms JsProof.Test262.BigIntWidth.Boundary.no_assert
#print axioms JsProof.Test262.BigIntWidth.Boundary.hole
#print axioms JsProof.Test262.BigIntWidth.Boundary.unbound_receiver
#print axioms JsProof.Test262.BigIntWidth.Boundary.late
