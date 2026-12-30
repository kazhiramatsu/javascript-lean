import Test262RegExpLineTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLineTable.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLineTable.lexAll s | none
  let c ← RegExpLineTable.parse ts
  return RegExpLineTable.check c

theorem complete : checked r#"var cases=["/ok/"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some false := by kernel_rfl
theorem escaped_backslash : checked r#"var cases=["/\\\\/"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some false := by kernel_rfl
theorem late_success : checked r#"var cases=["/x\\","/[a]/"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLineTable.Wrong.complete
#print axioms JsProof.Test262.RegExpLineTable.Wrong.escaped_backslash
#print axioms JsProof.Test262.RegExpLineTable.Wrong.late_success

end JsProof.Test262.RegExpLineTable.Wrong
