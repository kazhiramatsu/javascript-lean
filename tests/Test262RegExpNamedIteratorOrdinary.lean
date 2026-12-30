import Test262RegExpNamedIterator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedIterator.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNamedIterator.lexAll s | none
  let c ← RegExpNamedIterator.parse ts
  return RegExpNamedIterator.check c

theorem first_capture : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = some true := by kernel_rfl
theorem later_capture : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("g".matchAll(/(?<k>f)|(?<k>g)/g),[["g",undefined,"g"]]);"# = some true := by kernel_rfl
theorem only_done : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("t".matchAll(/(?<v>q)|(?<v>p)/g),[]);"# = some true := by kernel_rfl
theorem independent : checked r#"function checkRuns(iter,rows){assert.compareIterator(iter,rows.map(expected=>{return entry=>assert.compareArray(entry,expected);}));}checkRuns("t".matchAll(/(?<v>q)|(?<v>p)/g),[]);checkRuns("f".matchAll(/(?<k>f)|(?<k>g)/g),[["f","f",undefined]]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedIterator.Ordinary.first_capture
#print axioms JsProof.Test262.RegExpNamedIterator.Ordinary.later_capture
#print axioms JsProof.Test262.RegExpNamedIterator.Ordinary.only_done
#print axioms JsProof.Test262.RegExpNamedIterator.Ordinary.independent

end JsProof.Test262.RegExpNamedIterator.Ordinary
