import Test262JSONStringEscapes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringEscapes.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringEscapes.lexAll s | return false
  return (JSONStringEscapes.parse ts).isSome

theorem excluded_same_line : admitted r#"var names={'\x0A':'\\n','\x0d':'\\r'} var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var names={'\x0A':'\\n','\x0A':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"var names={'':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_empty_separator : admitted r#"var names={'\x0A':'','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var names={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[raw]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_radix : admitted r#"var names={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(10)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_mutable : admitted r#"var names={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var code=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_interpolation : admitted r#"var names={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code()}":"${back}!"}`);"# = false := by kernel_rfl
theorem excluded_global : admitted r#"var Object={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(Object).join("");var code=Object.values(Object).join("");var rev=Object.keys(Object).reverse().join("");var back=Object.values(Object).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in Object){var tally=line.split(Object[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+Object[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_same_line
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_duplicate
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_empty
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_empty_separator
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_dynamic
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_radix
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_mutable
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_interpolation
#print axioms JsProof.Test262.JSONStringEscapes.Boundary.excluded_global

end JsProof.Test262.JSONStringEscapes.Boundary
