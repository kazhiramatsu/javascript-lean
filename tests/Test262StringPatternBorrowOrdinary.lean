import Test262StringPatternBorrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternBorrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternBorrow.lexAll s | none
  let c ← StringPatternBorrow.parse ts
  return StringPatternBorrow.check c

theorem integer : checked r#"var rx=/71/;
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
if (code.match(rx).input !== String(code)) {
  throw new Test262Error("mismatch: " + code.match(rx).input);
}
"# = some true := by kernel_rfl
theorem rounded : checked r#"var rx=/00$/;
var code=90071992547409920001;
Number.prototype.match=String.prototype.match;
if (code.match(rx)[0] !== "00") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
"# = some true := by kernel_rfl
theorem flag : checked r#"var boxVal = new Boolean;
boxVal.search = String.prototype.search;
if (boxVal.search(function() { return false; }()) !== 0) { throw new Test262Error("borrow mismatch " + boxVal.search(function() { return false; }())); }
"# = some true := by kernel_rfl
theorem wrapper : checked r#"var boxVal = new Object(false);
boxVal.match = String.prototype.match;
if (boxVal.match(false)[0] !== "false") { throw new Test262Error("borrow mismatch " + boxVal.match(false)[0]); }
"# = some true := by kernel_rfl
theorem replacement : checked r#"var boxVal = new Object(false);
boxVal.replace = String.prototype.replace;
if (boxVal.replace(false, 2) !== "2") { throw new Test262Error("borrow mismatch " + boxVal.replace(false, 2)); }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternBorrow.Ordinary.integer
#print axioms JsProof.Test262.StringPatternBorrow.Ordinary.rounded
#print axioms JsProof.Test262.StringPatternBorrow.Ordinary.flag
#print axioms JsProof.Test262.StringPatternBorrow.Ordinary.wrapper
#print axioms JsProof.Test262.StringPatternBorrow.Ordinary.replacement

end JsProof.Test262.StringPatternBorrow.Ordinary
