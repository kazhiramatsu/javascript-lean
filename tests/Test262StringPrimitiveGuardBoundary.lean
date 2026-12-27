import Test262StringPrimitiveGuard
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPrimitiveGuard.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_mismatched : accepted "const dataset=[[false,Number.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_missing_reset : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_wrong_set : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.valueOf=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_bad_order : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\ndelete holder.toString;let got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_slow_asi : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}let got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_unknown : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(holder);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_template : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_dynamic : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}${unexpected()}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_mismatch : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.toWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_value_type : accepted "const dataset=[[-2,'-2',Number.prototype],[-3n,'-3',BigInt.prototype],];\nfor(const [item,holder,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};\nlet got=String.prototype.toWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,text,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');};\nassert.throws(TypeError,()=>String.prototype.toWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_rebound : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet item=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);" = false := by kernel_rfl

theorem excluded_trailing : accepted "const dataset=[[false,Boolean.prototype]];\nfor(const [item,holder] of dataset){\nholder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}\nlet got=String.prototype.isWellFormed.call(item);delete holder.toString;\nassert.sameValue(got,true,`checked ${typeof item}`);}\nSymbol.prototype.toString=function(){throw new TypeError('bad');}\nassert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);throw 9;" = false := by kernel_rfl

end JsProof.Test262.StringPrimitiveGuard.Boundary

#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_mismatched
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_missing_reset
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_wrong_set
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_bad_order
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_slow_asi
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_template
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_dynamic
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_mismatch
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_value_type
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_rebound
#print axioms JsProof.Test262.StringPrimitiveGuard.Boundary.excluded_trailing
