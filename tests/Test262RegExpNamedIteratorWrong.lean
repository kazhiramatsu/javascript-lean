import Test262RegExpNamedIterator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedIterator.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNamedIterator.lexAll s | none
  let c ← RegExpNamedIterator.parse ts
  return RegExpNamedIterator.check c

theorem wrong_branch : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f",undefined,"f"]]);"# = some false := by kernel_rfl
theorem late_exhaustion : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("qp".matchAll(/(?<v>q)|(?<v>p)/g),[]);"# = some false := by kernel_rfl
theorem early_exhaustion : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("x".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = some false := by kernel_rfl
theorem wrong_size : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("g".matchAll(/(?<k>f)|(?<k>g)/g),[["g",undefined]]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedIterator.Wrong.wrong_branch
#print axioms JsProof.Test262.RegExpNamedIterator.Wrong.late_exhaustion
#print axioms JsProof.Test262.RegExpNamedIterator.Wrong.early_exhaustion
#print axioms JsProof.Test262.RegExpNamedIterator.Wrong.wrong_size

end JsProof.Test262.RegExpNamedIterator.Wrong
