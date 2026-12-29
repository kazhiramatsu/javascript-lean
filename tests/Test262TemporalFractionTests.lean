import Test262TemporalFraction
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
namespace JsProof.Test262.TemporalFraction.Inspection
open Objects Objects.Temporal

private def accepts (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  return check (← parse ts)

def one (m n : String) (key := "field") :=
  "assert.throws(RangeError, () => " ++ m ++ "({[" ++ key ++ "]:" ++ n ++ "}));"

def loop (name text : String) :=
  "const fields = [" ++ name ++ ",]; fields.forEach((field)=>{" ++ text ++ "});"

def prog (ctor op names : String) (num := "-1.5") :=
  accepts ("const instance=new Temporal." ++ ctor ++ "; " ++
    loop names (one ("instance." ++ op) "1.5" ++ one ("instance." ++ op) num))

example : prog "Duration()" "with" "'nanoseconds','years'" = some true := by kernel_rfl
example : prog "Duration()" "with" "'day'" = some false := by kernel_rfl
example : prog "PlainDate(2001,2,29)" "add" "'days'" = some false := by kernel_rfl
example : prog "PlainDate(2004,2,29)" "add" "'days'" = some true := by kernel_rfl
example : prog "PlainDate(2004,2,29)" "with" "'days'" = some false := by kernel_rfl
example : prog "Instant(123n)" "subtract" "'months'" = some true := by kernel_rfl
example : prog "Instant(0n)" "subtract" "'seconds'" "1. 5" = none := by kernel_rfl
example : prog "Duration()" "with" "'months'" "1.0" = none := by kernel_rfl
example : prog "Duration()" "add" "'months'" "1.50" = none := by kernel_rfl
example : prog "ZonedDateTime(245_000n,'UTC')" "subtract" "'weeks','microseconds'" =
    some true := by kernel_rfl
example : accepts (loop "'minutes'" (one "Temporal.Duration.from" "1.5")) =
    some true := by kernel_rfl
example : accepts (loop "'minutes'" (one "Temporal.Duration.from" "1.5" "fields")) =
    none := by kernel_rfl
example : accepts (loop "'minutes'" (one "instance.add" "-1.5")) = none := by kernel_rfl
example : accepts (loop "'days'" (one "Temporal.Duration.from" "-1.5") ++ "throw 2;") =
    none := by kernel_rfl

end JsProof.Test262.TemporalFraction.Inspection

#print axioms JsProof.Test262.TemporalFraction.negate
#print axioms JsProof.Test262.TemporalFraction.exact
#print axioms JsProof.Test262.TemporalFraction.not_integral
#print axioms JsProof.Test262.TemporalFraction.no_integer
#print axioms JsProof.Test262.TemporalFraction.fail_before_next
#print axioms JsProof.Test262.TemporalFraction.attempt
#print axioms JsProof.Test262.TemporalFraction.along
#print axioms JsProof.Test262.TemporalFraction.verified
#print axioms JsProof.Test262.TemporalFraction.parse
#print axioms JsProof.Test262.TemporalFraction.pass
#print axioms JsProof.Test262.TemporalFraction.execution
