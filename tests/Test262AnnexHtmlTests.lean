import Test262AnnexHtml
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml.Tests

def inspect (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

def normal (call expected : String) : String :=
  "assert.sameValue(" ++ call ++ ",'" ++ expected ++ "');"

def abrupt (call error : String) : String :=
  "assert.throws(" ++ error ++ ",function(){" ++ call ++ ";});"

def throws (name gap : String) : String :=
  "var " ++ name ++ "={toString:function(){throw" ++ gap ++ "new Test262Error();}};"

example : inspect (normal "'text'.link('a\\x22\\x22b')" "<a href=\"a&quot;&quot;b\">text</a>") =
    some true := by kernel_rfl
example : inspect (normal "'\\x22'.anchor('<')" "<a name=\"<\">\"</a>") = some true := by kernel_rfl
example : inspect (normal "'\\uD800'.big()" "<big>\\uD800</big>") = some true := by kernel_rfl
example : inspect (normal "'b'.fontcolor()" "<font color=\"undefined\">b</font>") =
    some true := by kernel_rfl
example : inspect (normal "String.prototype.fontsize.call(0x0e,0x11)"
    "<font size=\"17\">14</font>") = some true := by kernel_rfl
example : inspect (normal "'test'.fixed()" "<tt>test</tt>" ++
    abrupt "String.prototype.bold.call(null)" "TypeError") = some true := by kernel_rfl
example : inspect (throws "attr" " " ++ normal "'ok'.italics(attr)" "<i>ok</i>") =
    some true := by kernel_rfl
example : inspect (throws "attr" " " ++ abrupt "''.anchor(attr)" "Test262Error") =
    some true := by kernel_rfl
example : inspect (throws "thisVal" " " ++
    abrupt "String.prototype.sub.call(thisVal)" "Test262Error") = some true := by kernel_rfl
example : inspect (throws "attr" " " ++
    abrupt "String.prototype.link.call(undefined,attr)" "TypeError") = some true := by kernel_rfl
example : run ⟨"a",some "name"⟩ .hook .hook = some ⟨first,.abrupt .test⟩ := by kernel_rfl
example : run ⟨"a",some "href"⟩ (.str []) .hook = some ⟨both,.abrupt .test⟩ := by kernel_rfl
example : inspect (normal "'html'.link('x')" "<a name=\"x\">html</a>") =
    some false := by kernel_rfl
example : inspect (normal "'b'.bold()" "<bold>b</bold>") = some false := by kernel_rfl
example : inspect (normal "'hi'.sub()" "<sub>hi</sub>" ++
    normal "'hi'.sup()" "<sub>hi</sub>") = some false := by kernel_rfl
example : inspect (normal "'hi'.unknown()" "<unknown>hi</unknown>") =
    some false := by kernel_rfl
example : inspect (throws "attr" " " ++ abrupt "''.link(thisVal)" "Test262Error") =
    some false := by kernel_rfl
example : inspect (throws "attr" " " ++ abrupt "''.link(attr)" "TypeError") =
    some false := by kernel_rfl
example : inspect (throws "attr" "/*\n*/" ++ abrupt "''.link(attr)" "Test262Error") =
    none := by kernel_rfl
example : inspect (normal "'a'.link(0x1fZ)" "<a href=\"31\">a</a>") = none := by kernel_rfl
example : inspect (normal "'a'.link('x')" "<a href=\"x\">a</a>" ++ " x();") = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl

end JsProof.Test262.AnnexHtml.Tests

#print axioms JsProof.Test262.AnnexHtml.escaped_iff
#print axioms JsProof.Test262.AnnexHtml.escaped_no_quote
#print axioms JsProof.Test262.AnnexHtml.escaped_length
#print axioms JsProof.Test262.AnnexHtml.fits_iff
#print axioms JsProof.Test262.AnnexHtml.complete_iff
#print axioms JsProof.Test262.AnnexHtml.run_iff
#print axioms JsProof.Test262.AnnexHtml.deterministic
#print axioms JsProof.Test262.AnnexHtml.skipped
#print axioms JsProof.Test262.AnnexHtml.receiver_first
#print axioms JsProof.Test262.AnnexHtml.evaluate_iff
#print axioms JsProof.Test262.AnnexHtml.all_iff
#print axioms JsProof.Test262.AnnexHtml.trace_unique
#print axioms JsProof.Test262.AnnexHtml.checked
#print axioms JsProof.Test262.AnnexHtml.pass
#print axioms JsProof.Test262.AnnexHtml.unique_execution
