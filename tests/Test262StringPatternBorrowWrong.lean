import Test262StringPatternBorrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternBorrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternBorrow.lexAll s | none
  let c ← StringPatternBorrow.parse ts
  return StringPatternBorrow.check c

theorem rawSpelling : checked r#"var rx=/71/;
rx.lastIndex=1;
var code=9007199254740993;
Number.prototype.match=String.prototype.match;
if (code.match(rx)[0] !== "71") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
if (code.match(rx).length !== 1) {
  throw new Test262Error("mismatch: " + code.match(rx).length);
}
if (code.match(rx).index !== 3) {
  throw new Test262Error("mismatch: " + code.match(rx).index);
}
if (code.match(rx).input !== "9007199254740993") {
  throw new Test262Error("mismatch: " + code.match(rx).input);
}
"# = some false := by kernel_rfl
theorem lastDigit : checked r#"var rx=/00$/;
var code=90071992547409920001;
Number.prototype.match=String.prototype.match;
if (code.match(rx)[0] !== "01") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
"# = some false := by kernel_rfl
theorem wrongBoolean : checked r#"var boxVal = new Boolean;
boxVal.search = String.prototype.search;
if (boxVal.search(function() { return false; }()) !== 1) { throw new Test262Error("borrow mismatch " + boxVal.search(function() { return false; }())); }
"# = some false := by kernel_rfl
theorem template : checked r#"var boxVal = new Object(false);
boxVal.replace = String.prototype.replace;
if (boxVal.replace(false, 2) !== "false") { throw new Test262Error("borrow mismatch " + boxVal.replace(false, 2)); }
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternBorrow.Wrong.rawSpelling
#print axioms JsProof.Test262.StringPatternBorrow.Wrong.lastDigit
#print axioms JsProof.Test262.StringPatternBorrow.Wrong.wrongBoolean
#print axioms JsProof.Test262.StringPatternBorrow.Wrong.template

end JsProof.Test262.StringPatternBorrow.Wrong
