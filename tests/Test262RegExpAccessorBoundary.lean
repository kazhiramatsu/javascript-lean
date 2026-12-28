import Test262RegExpAccessor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpAccessor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_mode : accepted "var obj={};Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){RegExp(obj);});" = false := by kernel_rfl

theorem excluded_ctor_only : accepted "var obj=Object.defineProperty({},\"constructor\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=Symbol()\nassert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_other_receiver : accepted "var obj={};Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(other);});" = false := by kernel_rfl

theorem excluded_missing : accepted "var obj=Object.defineProperty({},\"constructor\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=Symbol() assert.throws(Test262Error,function(){RegExp(obj);});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Symbol={};Object.defineProperty(Symbol,\"flags\",{get:function(){throw new Test262Error(\"access\");}});Symbol[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(Symbol);});" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "var obj={};Object.defineProperty(obj,\"global\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_altered : accepted "var obj={};function SentinelError(){}Object.defineProperty(obj,\"source\",{get:function(){return new SentinelError();}});Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=[];assert.throws(SentinelError,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_mutating : accepted "var obj={};function SentinelError(){}Object.defineProperty(obj,\"source\",{get:function(){obj.x=1;throw new SentinelError();}});Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=[];assert.throws(SentinelError,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_mix : accepted "var obj={};function SentinelError(){}Object.defineProperty(obj,\"source\",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,\"source\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=[];assert.throws(SentinelError,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_unknown : accepted "var obj={};function SentinelError(){}Object.defineProperty(obj,\"source\",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=[];assert.throws(OtherError,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_negative : accepted "var obj={};Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=false;assert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_no_new : accepted "var obj={};Object.defineProperty(obj,\"flags\",{get:function(){throw Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_setter : accepted "var obj={};Object.defineProperty(obj,\"flags\",{set:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_comment_line : accepted "var obj={};Object.defineProperty(obj,\"flags\",{get:function(){throw/*\r\n*/new Test262Error(\"access\");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(obj);});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var obj={};function SentinelError(){}Object.defineProperty(obj,\"source\",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,\"flags\",{get:function(){throw new Test262Error(\"access\");}});obj[Symbol.match]=[];assert.throws(SentinelError,function(){new RegExp(obj);});throw 1;" = false := by kernel_rfl

end JsProof.Test262.RegExpAccessor.Boundary

#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_wrong_mode
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_ctor_only
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_other_receiver
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_altered
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_mutating
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_mix
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_negative
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_no_new
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_comment_line
#print axioms JsProof.Test262.RegExpAccessor.Boundary.excluded_trailing
