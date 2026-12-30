import Test262RegExpDuckApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckApply.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_incoming_change : admitted r#"re.lastIndex=called;"# = false := by kernel_rfl
theorem excluded_injection : admitted r#"Reflect.apply(method,re,[input,0]);"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"Reflect.apply(other,re,[input]);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"Reflect.apply(method,regExp,[input]);"# = false := by kernel_rfl
theorem excluded_switchGetter : admitted r#"get flags(){return this.flags;}"# = false := by kernel_rfl
theorem excluded_bad_effect : admitted r#"called=false;"# = false := by kernel_rfl
theorem excluded_wrong_return : admitted r#"return re.lastIndex;"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"re[Symbol.replace](input);"# = false := by kernel_rfl
theorem excluded_not_locked : admitted r#"Object.defineProperty(re,'lastIndex',{value:8,writable:true});"# = false := by kernel_rfl
theorem excluded_wrong_throw : admitted r#"assert.throws(RangeError,()=>Reflect.apply(method,re,[input]));"# = false := by kernel_rfl
theorem excluded_omit_braces : admitted r#"if(re.global||re.sticky)"# = false := by kernel_rfl
theorem excluded_faulty_source : admitted r#"return this.regExp.exec(args);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_incoming_change
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_injection
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_switchGetter
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_bad_effect
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_wrong_return
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_prototype
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_not_locked
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_wrong_throw
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_omit_braces
#print axioms JsProof.Test262.RegExpDuckApply.Boundary.excluded_faulty_source

end JsProof.Test262.RegExpDuckApply.Boundary
