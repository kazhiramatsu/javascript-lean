import Test262Frame
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FrameScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unknown_host : accepted "var obj=new Map();" = false := by kernel_rfl

theorem global_array : accepted "var Array=[];" = false := by kernel_rfl

theorem global_object : accepted "var Object=[];" = false := by kernel_rfl

theorem global_eval : accepted "var eval=true;" = false := by kernel_rfl

theorem global_arguments : accepted "var arguments=1;" = false := by kernel_rfl

theorem intrinsic_proto : accepted "Array.prototype.res=1;" = false := by kernel_rfl

theorem assign_direct : accepted "Array.prototype.map=eval;" = false := by kernel_rfl

theorem rename_callback : accepted "callbackfn=eval;" = false := by kernel_rfl

theorem direct_eval : accepted "var a=eval('1');" = false := by kernel_rfl

theorem dynamic_this : accepted "var arr=[1].map(eval);" = false := by kernel_rfl

theorem global_call : accepted "var a=Function('return this')();" = false := by kernel_rfl

theorem dynamic_dispatch : accepted "var a=[1].map.call([1],foo);" = false := by kernel_rfl

theorem unknown_ref : accepted "var obj=JSON.parse('0');" = false := by kernel_rfl

theorem host_introspection : accepted "var obj=this.globalThis;" = false := by kernel_rfl

theorem date_now : accepted "var o=new Date();" = false := by kernel_rfl

theorem date_error : accepted "var o=new Date(2);" = false := by kernel_rfl

theorem date_time : accepted "var o=new Date(0);var a=o.getTime();" = false := by kernel_rfl

theorem regex_flags : accepted "var obj=new RegExp('abc','g');" = false := by kernel_rfl

theorem error_message : accepted "var obj=new RangeError('oops');" = false := by kernel_rfl

theorem arguments_name : accepted "function callbackfn(arguments){return arguments;}" = false := by kernel_rfl

theorem repeated_formal : accepted "function callbackfn(a,a){return arguments;}" = false := by kernel_rfl

theorem callee : accepted "function callbackfn(){return arguments.callee;}" = false := by kernel_rfl

theorem arguments_write : accepted "function callbackfn(){arguments[0]=0;}" = false := by kernel_rfl

theorem mapped_escape : accepted "function callbackfn(v){v+=3;return arguments[0];}" = false := by kernel_rfl

theorem prototype_trap : accepted "Object.setPrototypeOf(obj,Array.prototype);" = false := by kernel_rfl

theorem getter : accepted "var obj={get length(){return 3;}};" = false := by kernel_rfl

theorem receiver_arrow : accepted "var a=[1].map(()=>this);" = false := by kernel_rfl

theorem strict_directive : accepted "function callbackfn(){'use strict';return this;}" = false := by kernel_rfl

theorem optional : accepted "function callbackfn(){return arguments?.length;}" = false := by kernel_rfl

theorem short_assignment : accepted "function callbackfn(){return obj&&=true;}" = false := by kernel_rfl

theorem comparison_precedence : accepted "function callbackfn(v){return !v===true;}" = false := by kernel_rfl

theorem mixed_operator : accepted "function callbackfn(v){return v+1===2;}" = false := by kernel_rfl

theorem unsupported_index : accepted "function callbackfn(v){return arguments[4294967295];}" = false := by kernel_rfl

theorem line_after_return : accepted "function callbackfn(){return\nthis;}" = false := by kernel_rfl

theorem block_after_return : accepted "function callbackfn(){return/*\r\n*/arguments;}" = false := by kernel_rfl

theorem split_increment : accepted "function callbackfn(){called\n++;}" = false := by kernel_rfl

theorem split_comment : accepted "function callbackfn(){called/*\r*/++;}" = false := by kernel_rfl

theorem split_var : accepted "var bCalled=false function callbackfn(){}" = false := by kernel_rfl

theorem malformed_end : accepted "assert(true); @" = false := by kernel_rfl

theorem unclosed : accepted "var arr=[1]; /*" = false := by kernel_rfl

end JsProof.Test262.FrameScripts.Boundary

#print axioms JsProof.Test262.FrameScripts.Boundary.unknown_host
#print axioms JsProof.Test262.FrameScripts.Boundary.global_array
#print axioms JsProof.Test262.FrameScripts.Boundary.global_object
#print axioms JsProof.Test262.FrameScripts.Boundary.global_eval
#print axioms JsProof.Test262.FrameScripts.Boundary.global_arguments
#print axioms JsProof.Test262.FrameScripts.Boundary.intrinsic_proto
#print axioms JsProof.Test262.FrameScripts.Boundary.assign_direct
#print axioms JsProof.Test262.FrameScripts.Boundary.rename_callback
#print axioms JsProof.Test262.FrameScripts.Boundary.direct_eval
#print axioms JsProof.Test262.FrameScripts.Boundary.dynamic_this
#print axioms JsProof.Test262.FrameScripts.Boundary.global_call
#print axioms JsProof.Test262.FrameScripts.Boundary.dynamic_dispatch
#print axioms JsProof.Test262.FrameScripts.Boundary.unknown_ref
#print axioms JsProof.Test262.FrameScripts.Boundary.host_introspection
#print axioms JsProof.Test262.FrameScripts.Boundary.date_now
#print axioms JsProof.Test262.FrameScripts.Boundary.date_error
#print axioms JsProof.Test262.FrameScripts.Boundary.date_time
#print axioms JsProof.Test262.FrameScripts.Boundary.regex_flags
#print axioms JsProof.Test262.FrameScripts.Boundary.error_message
#print axioms JsProof.Test262.FrameScripts.Boundary.arguments_name
#print axioms JsProof.Test262.FrameScripts.Boundary.repeated_formal
#print axioms JsProof.Test262.FrameScripts.Boundary.callee
#print axioms JsProof.Test262.FrameScripts.Boundary.arguments_write
#print axioms JsProof.Test262.FrameScripts.Boundary.mapped_escape
#print axioms JsProof.Test262.FrameScripts.Boundary.prototype_trap
#print axioms JsProof.Test262.FrameScripts.Boundary.getter
#print axioms JsProof.Test262.FrameScripts.Boundary.receiver_arrow
#print axioms JsProof.Test262.FrameScripts.Boundary.strict_directive
#print axioms JsProof.Test262.FrameScripts.Boundary.optional
#print axioms JsProof.Test262.FrameScripts.Boundary.short_assignment
#print axioms JsProof.Test262.FrameScripts.Boundary.comparison_precedence
#print axioms JsProof.Test262.FrameScripts.Boundary.mixed_operator
#print axioms JsProof.Test262.FrameScripts.Boundary.unsupported_index
#print axioms JsProof.Test262.FrameScripts.Boundary.line_after_return
#print axioms JsProof.Test262.FrameScripts.Boundary.block_after_return
#print axioms JsProof.Test262.FrameScripts.Boundary.split_increment
#print axioms JsProof.Test262.FrameScripts.Boundary.split_comment
#print axioms JsProof.Test262.FrameScripts.Boundary.split_var
#print axioms JsProof.Test262.FrameScripts.Boundary.malformed_end
#print axioms JsProof.Test262.FrameScripts.Boundary.unclosed
