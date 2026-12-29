import Test262UriLiteral
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriLiteral.Tests

open JsProof.Values

def inspect (s : String) : Bool :=
  match (lex s).toOption.bind parse with
  | none => false
  | some rows => approved rows

example : checked .encode [65536] .uriError = false := by kernel_rfl
example : approved [] = false := by kernel_rfl
example : inspect "if (decodeURI(\"%2b\") !== \"%2b\") {throw new Test262Error(\"reason\");} if (decodeURIComponent(\"%2b\") !== \"+\") {throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "if (decodeURI(\"%F0%9f%98%80\") !== \"😀\") {throw new Test262Error(\"reason\");} if(encodeURIComponent(\"ж\")!==\"%D0%B6\"){throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "if ((encodeURI(\"\\v\") !== \"%0B\") && encodeURI(\"\\v\") !== \"%0b\"){throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"a#\") !== \"a%23\") && (encodeURIComponent(\"a#\")!==\"a\"+\"%23\".toLowerCase())) {throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"文\") !== \"%E6%96%87\") && ((encodeURIComponent(\"文\")!==\"\"+\"%E6%96%87\".toLowerCase()))) {throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "var result = true;try{decodeURI(\"abc%z\");result=false;}catch(e){if ((e instanceof URIError)!==true){result=false;}}if(result!==true){throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "assert.throws(URIError,function CHECK3(){decodeURIComponent(\"%F5%80%80%80\");},\"range\");assert.throws(URIError,function CHECK4(){encodeURI(\"\\ud800\");},\"unit\");" = true := by kernel_rfl
example : inspect "if(encodeURI(\"a?b\")!==\"a?b\"){throw new Test262Error(\"reason\");}" = true := by kernel_rfl
example : inspect "if (decodeURI(\"%2b\") !== \"+\") {throw new Test262Error(\"reason\");} if (decodeURIComponent(\"%2b\") !== \"+\") {throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if (decodeURI(\"%F0%9f%98%80\") !== \"☹\") {throw new Test262Error(\"reason\");} if(encodeURIComponent(\"ж\")!==\"%D0%B6\"){throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if ((encodeURI(\"\\v\") !== \"%0b\") && encodeURI(\"\\v\") !== \"%0b\"){throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if ((decodeURI(\"a#\") !== \"a%23\") && (encodeURIComponent(\"a#\")!==\"a\"+\"%23\".toLowerCase())) {throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"文\") !== \"%E6%96%87\") && ((encodeURIComponent(\"文\")!==\"\"+\"%E6%96%87\".toUpperCase()))) {throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"文\") !== \"%E6%96%87\") && ((encodeURIComponent(\"文\")!==\"\"+\"%E6%96%87\".toLowerCase())) {throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "var result = true;try{decodeURI(\"abc%z\");result=false;}catch(e){if ((e instanceof TypeError)!==true){result=false;}}if(result!==true){throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "var result = true;try{decodeURI(\"abc%2B\");result=false;}catch(e){if ((e instanceof URIError)!==true){result=false;}}if(result!==true){throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "assert.throws(URIError,function CHECK3(){decodeURIComponent(\"%F5%80%80%80\");},\"range\");assert.throws(URIError,function encodeURI(){encodeURI(\"\\ud800\");},\"unit\");" = false := by kernel_rfl
example : inspect "assert.throws(URIError,function URIError(){decodeURIComponent(\"%F5%80%80%80\");},\"range\");assert.throws(URIError,function CHECK4(){encodeURI(\"\\ud800\");},\"unit\");" = false := by kernel_rfl
example : inspect "assert.throws(URIError,function CHECK3(){decodeURIComponent(\"%F0%90%80%80\");},\"range\");assert.throws(URIError,function CHECK4(){encodeURI(\"\\ud800\");},\"unit\");" = false := by kernel_rfl
example : inspect "assert.throws(URIError,function CHECK3(){decodeURIComponent(\"%F5%80%80%80\");},\"range\");assert.throws(URIError,function CHECK4(){encodeURI(\"\\ud800\");},\"unit\");;" = false := by kernel_rfl
example : inspect "if(encodeURI(\"a?b\")!==\"a?b\"){throw\nnew Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "if (decodeURI(\"%F0%9f%98%80\") != \"😀\") {throw new Test262Error(\"reason\");} if(encodeURIComponent(\"ж\")!==\"%D0%B6\"){throw new Test262Error(\"reason\");}" = false := by kernel_rfl
example : inspect "" = false := by kernel_rfl
-- The right branch retains its own input, yet a passing certificate
-- still requires the first comparison to short-circuit it.
example : ((lex "if ((encodeURIComponent(\"#\") !== \"%23\") && ((encodeURIComponent(\"%23\") !== \"\"+\"%23\".toLowerCase()))) {throw new Test262Error(\"alternate\");}").toOption.bind parse) =
    some [⟨.encodePart,[35],.equal [37,50,51] (some (.lowerTail [37,50,51] [] [37,50,51]))⟩] := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"#\") !== \"%23\") && ((encodeURIComponent(\"%23\") !== \"\"+\"%23\".toLowerCase()))) {throw new Test262Error(\"alternate\");}" = true := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"#\") !== \"x\") && encodeURIComponent(\"%23\") !== \"%2523\") {throw new Test262Error(\"alternate\");}" = false := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"#\") !== \"%23\") && ((encodeURI(\"%23\") !== \"\"+\"%23\".toLowerCase()))) {throw new Test262Error(\"alternate\");}" = false := by kernel_rfl
example : inspect "if ((encodeURIComponent(\"#\") !== \"%23\") && ((encodeURIComponent(other) !== \"\"+\"%23\".toLowerCase()))) {throw new Test262Error(\"alternate\");}" = false := by kernel_rfl


end JsProof.Test262.UriLiteral.Tests

#print axioms JsProof.Test262.UriLiteral.invoke
#print axioms JsProof.Test262.UriLiteral.Algorithm
#print axioms JsProof.Test262.UriLiteral.invoke_iff
#print axioms JsProof.Test262.UriLiteral.fits
#print axioms JsProof.Test262.UriLiteral.Fits
#print axioms JsProof.Test262.UriLiteral.fits_iff
#print axioms JsProof.Test262.UriLiteral.checked
#print axioms JsProof.Test262.UriLiteral.Call
#print axioms JsProof.Test262.UriLiteral.checked_iff
#print axioms JsProof.Test262.UriLiteral.Call.unique
#print axioms JsProof.Test262.UriLiteral.constructor_read
#print axioms JsProof.Test262.UriLiteral.Alternate
#print axioms JsProof.Test262.UriLiteral.Expect
#print axioms JsProof.Test262.UriLiteral.Row
#print axioms JsProof.Test262.UriLiteral.Expect.result
#print axioms JsProof.Test262.UriLiteral.Expect.allocations
#print axioms JsProof.Test262.UriLiteral.Program
#print axioms JsProof.Test262.UriLiteral.valid
#print axioms JsProof.Test262.UriLiteral.count
#print axioms JsProof.Test262.UriLiteral.Observed
#print axioms JsProof.Test262.UriLiteral.observe
#print axioms JsProof.Test262.UriLiteral.Observed.allocations
#print axioms JsProof.Test262.UriLiteral.Runs
#print axioms JsProof.Test262.UriLiteral.Runs.size
#print axioms JsProof.Test262.UriLiteral.Runs.checks
#print axioms JsProof.Test262.UriLiteral.executes
#print axioms JsProof.Test262.UriLiteral.approved
#print axioms JsProof.Test262.UriLiteral.Passes
#print axioms JsProof.Test262.UriLiteral.approved_iff
#print axioms JsProof.Test262.UriLiteral.Read.call
#print axioms JsProof.Test262.UriLiteral.Read.repeated
#print axioms JsProof.Test262.UriLiteral.Read.alternate
#print axioms JsProof.Test262.UriLiteral.Read.equal
#print axioms JsProof.Test262.UriLiteral.Read.attempt
#print axioms JsProof.Test262.UriLiteral.Read.callback
#print axioms JsProof.Test262.UriLiteral.Read.stop
#print axioms JsProof.Test262.UriLiteral.Read.rows
#print axioms JsProof.Test262.UriLiteral.lex
#print axioms JsProof.Test262.UriLiteral.parse
#print axioms JsProof.Test262.UriLiteral.Pass
#print axioms JsProof.Test262.UriLiteral.verified
#print axioms JsProof.Test262.UriLiteral.Pass.replay
