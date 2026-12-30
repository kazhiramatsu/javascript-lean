import Test262RegExpBufferTableRows
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.RegExpBufferTable.Tests
open Objects.RegExpBuffer (Anchor)

def valid (a : Anchor) (s : String) := (validate a s none).isSome

theorem end_row : valid .stop r#"var terminators = [
["\r","tag0"],
];
for (var i=0;i<terminators.length;i++) {
var lts=terminators[i][0],desc=terminators[i][1];
assert(!/p\z/v.test("p"+lts),desc);}"# = true := by kernel_rfl

theorem pair : valid .terminal r#"var terminators = [
["\r","tag0"],
];
for (var i=0;i<terminators.length;i++) {
for (var j=0;j<terminators.length;j++) {
var lts=terminators[i][0]+terminators[j][0],desc=terminators[i][1]+terminators[j][1];
var expected=lts==="\r\n";
assert.sameValue(/p\Z/u.test("p"+lts),expected,"R"+(expected?"Y":"N")+desc);}
}"# = true := by kernel_rfl

theorem inner : valid .terminal r#"assert.sameValue(/(?<=p\Z)[^]/v.exec("p\r\n")[0],"\r","ok");"# = true := by kernel_rfl

theorem no_alias : valid .stop r#"var terminators = [
["\r","tag0"],
];
for (var i=0;i<terminators.length;i++) {
var lts=terminators[i][0],desc=terminators[i][0];
assert(!/p\z/v.test("p"+lts),desc);}"# = false := by kernel_rfl

theorem no_early : valid .stop r#"for (var i=0;i<terminators.length;i++) {
var lts=terminators[i][0],desc=terminators[i][1];
assert(!/p\z/v.test("p"+lts),desc);}var terminators = [
["\r","tag0"],
];
"# = false := by kernel_rfl

theorem no_source : valid .stop r#"assert(/p\z/v.test("p"),desc);"# = false := by kernel_rfl

theorem no_expected : valid .terminal r#"assert.sameValue(/p\Z/u.test("p"+lts),expected,"R"+(expected?"Y":"N")+desc);"# = false := by kernel_rfl

theorem no_linefeed : RegExpArrowScan.first "i\n++" = none := by kernel_rfl
theorem no_linecomment : RegExpArrowScan.first "i/*\n*/++" = none := by kernel_rfl
theorem no_cr : RegExpArrowScan.first "i\r++" = none := by kernel_rfl
theorem no_crlf : RegExpArrowScan.first "i\r\n++" = none := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferTable.Tests.end_row
#print axioms JsProof.Test262.RegExpBufferTable.Tests.pair
#print axioms JsProof.Test262.RegExpBufferTable.Tests.inner
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_alias
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_early
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_source
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_expected
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_linefeed
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_linecomment
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_cr
#print axioms JsProof.Test262.RegExpBufferTable.Tests.no_crlf

end JsProof.Test262.RegExpBufferTable.Tests
