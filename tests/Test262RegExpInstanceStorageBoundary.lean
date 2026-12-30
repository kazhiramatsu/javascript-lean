import Test262RegExpInstanceStorage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInstanceStorage.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_altered : admitted r#"get: Function('return /a/;')}];"# = false := by kernel_rfl
theorem excluded_other : admitted r#"checkRegExp(new Function('return /(?:)/;')(),'extra',0);"# = false := by kernel_rfl
theorem excluded_third : admitted r#"Function('return /(?:)/;');"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"get:Function('return /(?:)/;')}];Function('return /(?:)/;');"# = false := by kernel_rfl
theorem excluded_wrong_field : admitted r#"Object.defineProperty(obj,p,{writable:expect.enumerable});"# = false := by kernel_rfl
theorem excluded_misread : admitted r#"assert.sameValue(d.value,d2.configurable,msg+':'+p+'?');"# = false := by kernel_rfl
theorem excluded_unsafely_small : admitted r#"while(Math.random()>0);"# = false := by kernel_rfl
theorem excluded_catch_effect : admitted r#"try{r.exec('a');}catch(e){throw e;}"# = false := by kernel_rfl
theorem excluded_leading : admitted r#"r.lastIndex=01;"# = false := by kernel_rfl
theorem excluded_line_break : admitted r#"get:function(){return/*open"# = false := by kernel_rfl
theorem excluded_question : admitted r#"for(var i=0;i<choices.length;i?)"# = false := by kernel_rfl
theorem excluded_differentKey : admitted r#"checkDataProperty(r,'exec',expect,msg);"# = false := by kernel_rfl
theorem no_third_call : bodySteps [] [.command (.newLiteral (.dynamic (Assignments.ascii payload))),.closing,.endLoop 1] = none := by kernel_rfl
theorem no_misplaced_factory : bodySteps [] [.factory (Assignments.ascii payload),.closing,.endLoop 1] = none := by kernel_rfl

#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_altered
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_third
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_misread
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_unsafely_small
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_catch_effect
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_leading
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_line_break
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_question
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.excluded_differentKey
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.no_third_call
#print axioms JsProof.Test262.RegExpInstanceStorage.Boundary.no_misplaced_factory

end JsProof.Test262.RegExpInstanceStorage.Boundary
