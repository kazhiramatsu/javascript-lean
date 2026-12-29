import Test262JSONStringEscapes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringEscapes.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringEscapes.lexAll s | none
  let c ← JSONStringEscapes.parse ts
  return JSONStringEscapes.check c

theorem newlines : checked r#"var names={'\x0A':'\\n','\x0d':'\\r'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2, "u="+mark.charCodeAt(0).toString(16)+" is "+names[mark]);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = some true := by kernel_rfl
theorem quote_pair : checked r#"var names={'"':'\\"','\\':'\\\\'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw+"-"]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2);}assert.sameValue(line,`{"x${code}-":"${back}!"}`);"# = some true := by kernel_rfl
theorem zero : checked r#"var names={'\x00':'\\u0000'}
var raw=Object.keys(names).join("");var code=Object.values(names).join("");var rev=Object.keys(names).reverse().join("");var back=Object.values(names).reverse().join("");var line=JSON.stringify({["x"+raw]:rev+"!"});for(var mark in names){var tally=line.split(names[mark]).length-1;assert.sameValue(tally,2);}assert.sameValue(line,`{"x${code}":"${back}!"}`);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringEscapes.Ordinary.newlines
#print axioms JsProof.Test262.JSONStringEscapes.Ordinary.quote_pair
#print axioms JsProof.Test262.JSONStringEscapes.Ordinary.zero

end JsProof.Test262.JSONStringEscapes.Ordinary
