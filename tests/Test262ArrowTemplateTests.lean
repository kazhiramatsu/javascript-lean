import Test262ArrowTemplate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowTemplate.Tests


open GeneratorMeta (ascii)
def arithmetic (s : String) : Bool :=
  match lex s with
  | .ok ts => match Read.maths "t" ts with
    | some (p,[]) => checked p
    | _ => false
  | .error _ => false

def projection (s : String) : Bool :=
  match lex s with
  | .ok ts => match Read.sourceCase "t" true ts with
    | some [] => true
    | _ => false
  | .error _ => false

example : arithmetic
    "var t=(a=`6${\"\"}`/2/3,b=`4`/2)=>a+b;assert.sameValue(t(),3,'test');" = true :=
  by kernel_rfl
example : projection
    "var t=(a=`${1}${/=>/.source}`)=>a;assert.sameValue(t(),'1=>','test');" = true :=
  by kernel_rfl

example : arithmetic "var t=(a=`8`/2/2)=>a;assert.sameValue(t(),8,'bad');" = false :=
  by kernel_rfl
example : arithmetic "var t=(a=`4`/2)\n=>a;assert.sameValue(t(),2,'bad');" = false :=
  by kernel_rfl
example : projection "var t=(a=`${1}${/=>/i.source}`)=>a;assert.sameValue(t(),'1=>','bad');" =
    false := by kernel_rfl
example : projection "var t=(a=`${1}${/=>/.flags}`)=>a;assert.sameValue(t(),'1=>','bad');" =
    false := by kernel_rfl
example : projection "var t=(a=`${1}${/=>/.source}`)=>a;assert.sameValue(t(),'=>','bad');" =
    false := by kernel_rfl

example : Read.interpolation close (bytes "${/[)]/.source}") = some () := by kernel_rfl
example : Read.interpolation close (bytes "${/[)]/.source}x") = none := by kernel_rfl

example : suffixResult plain = (.complete,second) := by rfl
example : suffixResult (replaceClose plain) = (.mismatch5 (ascii "[\\x29]"),first) := by rfl
example : suffixResult (replaceArrow plain) = (.mismatch6 (ascii "1[=]>"),second) := by rfl
example : suffixResult (replaceClose (replaceArrow plain)) =
    (.mismatch5 (ascii "[\\x29]"),first) := by rfl

example : (replaceArrow plain) close = plain close := by rfl
example : (replaceClose plain) arrow = plain arrow := by rfl
example : Allowed (replaceClose (replaceArrow plain)) :=
  (replace_close (replace_arrow literal_allowed).1).1


end JsProof.Test262.ArrowTemplate.Tests

#print axioms JsProof.Test262.ArrowTemplate.Equivalent
#print axioms JsProof.Test262.ArrowTemplate.equivalent_iff
#print axioms JsProof.Test262.ArrowTemplate.same_search
#print axioms JsProof.Test262.ArrowTemplate.parsed_display
#print axioms JsProof.Test262.ArrowTemplate.close
#print axioms JsProof.Test262.ArrowTemplate.arrow
#print axioms JsProof.Test262.ArrowTemplate.Allowed
#print axioms JsProof.Test262.ArrowTemplate.plain
#print axioms JsProof.Test262.ArrowTemplate.replaceClose
#print axioms JsProof.Test262.ArrowTemplate.replaceArrow
#print axioms JsProof.Test262.ArrowTemplate.literal_allowed
#print axioms JsProof.Test262.ArrowTemplate.close_allowed
#print axioms JsProof.Test262.ArrowTemplate.arrow_allowed
#print axioms JsProof.Test262.ArrowTemplate.replace_close
#print axioms JsProof.Test262.ArrowTemplate.replace_arrow
#print axioms JsProof.Test262.ArrowTemplate.raw
#print axioms JsProof.Test262.ArrowTemplate.slots
#print axioms JsProof.Test262.ArrowTemplate.readSource
#print axioms JsProof.Test262.ArrowTemplate.Query
#print axioms JsProof.Test262.ArrowTemplate.query
#print axioms JsProof.Test262.ArrowTemplate.render_change
#print axioms JsProof.Test262.ArrowTemplate.initial
#print axioms JsProof.Test262.ArrowTemplate.first
#print axioms JsProof.Test262.ArrowTemplate.second
#print axioms JsProof.Test262.ArrowTemplate.first_source
#print axioms JsProof.Test262.ArrowTemplate.second_source
#print axioms JsProof.Test262.ArrowTemplate.fresh_both
#print axioms JsProof.Test262.ArrowTemplate.Scope
#print axioms JsProof.Test262.ArrowTemplate.Division
#print axioms JsProof.Test262.ArrowTemplate.Division.template
#print axioms JsProof.Test262.ArrowTemplate.empty_substitution
#print axioms JsProof.Test262.ArrowTemplate.divide
#print axioms JsProof.Test262.ArrowTemplate.Divides
#print axioms JsProof.Test262.ArrowTemplate.divide_iff
#print axioms JsProof.Test262.ArrowTemplate.Division.eval
#print axioms JsProof.Test262.ArrowTemplate.division_iff
#print axioms JsProof.Test262.ArrowTemplate.Arithmetic
#print axioms JsProof.Test262.ArrowTemplate.expression
#print axioms JsProof.Test262.ArrowTemplate.one
#print axioms JsProof.Test262.ArrowTemplate.two
#print axioms JsProof.Test262.ArrowTemplate.init
#print axioms JsProof.Test262.ArrowTemplate.Initialized
#print axioms JsProof.Test262.ArrowTemplate.init_iff
#print axioms JsProof.Test262.ArrowTemplate.arithmetic
#print axioms JsProof.Test262.ArrowTemplate.Compared
#print axioms JsProof.Test262.ArrowTemplate.checked
#print axioms JsProof.Test262.ArrowTemplate.checked_iff
#print axioms JsProof.Test262.ArrowTemplate.Program
#print axioms JsProof.Test262.ArrowTemplate.check
#print axioms JsProof.Test262.ArrowTemplate.ArithmeticPass
#print axioms JsProof.Test262.ArrowTemplate.check_iff
#print axioms JsProof.Test262.ArrowTemplate.Outcome
#print axioms JsProof.Test262.ArrowTemplate.Outcome.passed
#print axioms JsProof.Test262.ArrowTemplate.arrowResult
#print axioms JsProof.Test262.ArrowTemplate.returns_default
#print axioms JsProof.Test262.ArrowTemplate.fifth
#print axioms JsProof.Test262.ArrowTemplate.sixth
#print axioms JsProof.Test262.ArrowTemplate.decimal_one
#print axioms JsProof.Test262.ArrowTemplate.fifth_eq
#print axioms JsProof.Test262.ArrowTemplate.sixth_eq
#print axioms JsProof.Test262.ArrowTemplate.execute
#print axioms JsProof.Test262.ArrowTemplate.Matching
#print axioms JsProof.Test262.ArrowTemplate.suffixResult
#print axioms JsProof.Test262.ArrowTemplate.follows
#print axioms JsProof.Test262.ArrowTemplate.complete_iff
#print axioms JsProof.Test262.ArrowTemplate.stop_fifth
#print axioms JsProof.Test262.ArrowTemplate.stop_sixth
#print axioms JsProof.Test262.ArrowTemplate.Scanner.inner
#print axioms JsProof.Test262.ArrowTemplate.Scanner.delimited
#print axioms JsProof.Test262.ArrowTemplate.Scanner.piece
#print axioms JsProof.Test262.ArrowTemplate.Scanner.scan
#print axioms JsProof.Test262.ArrowTemplate.Scanner.Scanned
#print axioms JsProof.Test262.ArrowTemplate.Scanner.scan_sound
#print axioms JsProof.Test262.ArrowTemplate.lex
#print axioms JsProof.Test262.ArrowTemplate.scanned
#print axioms JsProof.Test262.ArrowTemplate.Read.template
#print axioms JsProof.Test262.ArrowTemplate.Read.decimal
#print axioms JsProof.Test262.ArrowTemplate.Read.divisors
#print axioms JsProof.Test262.ArrowTemplate.Read.division
#print axioms JsProof.Test262.ArrowTemplate.Read.beginArrow
#print axioms JsProof.Test262.ArrowTemplate.Read.ending
#print axioms JsProof.Test262.ArrowTemplate.Read.message
#print axioms JsProof.Test262.ArrowTemplate.Read.maths
#print axioms JsProof.Test262.ArrowTemplate.Read.interpolation
#print axioms JsProof.Test262.ArrowTemplate.Read.interpolation_sound
#print axioms JsProof.Test262.ArrowTemplate.Read.sourceCase
#print axioms JsProof.Test262.ArrowTemplate.Read.script
#print axioms JsProof.Test262.ArrowTemplate.parse
#print axioms JsProof.Test262.ArrowTemplate.parse_iff
#print axioms JsProof.Test262.ArrowTemplate.alternative_five
#print axioms JsProof.Test262.ArrowTemplate.alternative_six
#print axioms JsProof.Test262.ArrowTemplate.Universal
#print axioms JsProof.Test262.ArrowTemplate.refuted
#print axioms JsProof.Test262.ArrowTemplate.Findings
#print axioms JsProof.Test262.ArrowTemplate.findings
#print axioms JsProof.Test262.ArrowTemplate.Diagnostic
#print axioms JsProof.Test262.ArrowTemplate.diagnostic_both
#print axioms JsProof.Test262.ArrowTemplate.replay
#print axioms JsProof.Test262.ArrowTemplate.Diagnostic.counterexample
