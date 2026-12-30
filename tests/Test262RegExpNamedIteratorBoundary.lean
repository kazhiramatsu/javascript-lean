import Test262RegExpNamedIterator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedIterator.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpNamedIterator.lexAll s | return false
  return (RegExpNamedIterator.parse ts).isSome

theorem excluded_same_arm : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_missing_global : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return expected=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return
entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_split_arrow : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry
=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(expected,entry);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",,"e"]]);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkThem("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);extra();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_same_arm
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_missing_global
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_split_arrow
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpNamedIterator.Boundary.excluded_extra

end JsProof.Test262.RegExpNamedIterator.Boundary
