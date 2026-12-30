import Test262RegExpLineTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLineTable.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLineTable.lexAll s | none
  let c ← RegExpLineTable.parse ts
  return RegExpLineTable.check c

theorem slash_end : checked r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some true := by kernel_rfl
theorem bracket_end : checked r#"var cases=["/p[9\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some true := by kernel_rfl
theorem escaped_lines : checked r#"var cases=["/t\\\n/","/z\\\r/","/[h\\\u2028]/","/[k\\\u2029]/"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some true := by kernel_rfl
theorem mixed : checked r#"var cases=["/p[0\\","/a\\\n/","/r\\","/a\r/"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLineTable.Ordinary.slash_end
#print axioms JsProof.Test262.RegExpLineTable.Ordinary.bracket_end
#print axioms JsProof.Test262.RegExpLineTable.Ordinary.escaped_lines
#print axioms JsProof.Test262.RegExpLineTable.Ordinary.mixed

end JsProof.Test262.RegExpLineTable.Ordinary
