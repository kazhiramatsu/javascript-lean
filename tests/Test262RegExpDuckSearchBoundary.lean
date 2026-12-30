import Test262RegExpDuckSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckSearch.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_wrong_this : admitted r#"this.lastIndex=lastIndex;"# = false := by kernel_rfl
theorem excluded_wrong_constructor : admitted r#"class DuckRegExp extends Array {"# = false := by kernel_rfl
theorem excluded_wrong_getter : admitted r#"get sticky(){return this.regExp.global;}"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"this.regExp.lastIndex=this.regExp.lastIndex;"# = false := by kernel_rfl
theorem excluded_spread_space : admitted r#"exec(. . .args){"# = false := by kernel_rfl
theorem excluded_omitted_argument : admitted r#"return this.regExp.exec();"# = false := by kernel_rfl
theorem excluded_missing_forward : admitted r#"return this.exec(...args);"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"Object.defineProperty(re,'exec',{value:lastIndex,writable:false});"# = false := by kernel_rfl
theorem excluded_relaxed : admitted r#"Object.defineProperty(re,'lastIndex',{value:lastIndex,writable:true});"# = false := by kernel_rfl
theorem excluded_bad_throw : admitted r#"assert.throws(RangeError,()=>re[Symbol.search](input));"# = false := by kernel_rfl
theorem excluded_convert : admitted r#"re.lastIndex=+badIndex;"# = false := by kernel_rfl
theorem excluded_wrong_calls : admitted r#"re[Symbol.match](input);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_this
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_constructor
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_getter
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_spread_space
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_omitted_argument
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_missing_forward
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_relaxed
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_bad_throw
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_convert
#print axioms JsProof.Test262.RegExpDuckSearch.Boundary.excluded_wrong_calls

end JsProof.Test262.RegExpDuckSearch.Boundary
