import Test262TemporalDurationReject
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 28000
namespace JsProof.Test262.TemporalDurationReject.Inspection
open Objects Objects.Temporal

def accepts (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  return check (← parse ts)

def buildCase (ctor body : String) :=
  "const instance = new Temporal." ++ ctor ++ "; " ++ body

def one (method arg error : String) :=
  "assert.throws(" ++ error ++ ", () => instance." ++ method ++ "(" ++ arg ++ "));"

def use (method arg error : String) :=
  accepts (buildCase "Duration(0,0,0,4)" (one method arg error))

example : use "with" "{minutes:-1}" "RangeError" = some true := by kernel_rfl
example : use "add" "{minutes:-1}" "RangeError" = some false := by kernel_rfl
example : use "with" "{days:0, minutes:-1}" "RangeError" = some false := by kernel_rfl
example : use "with" "{seconds:0}" "TypeError" = some false := by kernel_rfl
example : use "subtract" "{years:4294967296}" "RangeError" = some true := by kernel_rfl
example : use "add" "{minute:0}" "TypeError" = some true := by kernel_rfl
example : use "add" "{__proto__:true}" "TypeError" = none := by kernel_rfl
example : use "add" "{years:2,years:-2}" "RangeError" = none := by kernel_rfl
example : use "add" "{hours:1,minutes:-9007199254740993}" "RangeError" = none := by kernel_rfl
example : use "with" "'P3W'" "TypeError" = some true := by kernel_rfl
example : use "add" "'P3W'" "TypeError" = some false := by kernel_rfl
example : use "add" "''" "RangeError" = some true := by kernel_rfl
example : use "add" "''" "TypeError" = some false := by kernel_rfl
example : use "with" "''" "RangeError" = some false := by kernel_rfl
example : use "add" "null" "TypeError" = some true := by kernel_rfl
example : use "add" "()\n=>{}" "TypeError" = none := by kernel_rfl
example : use "add" "()=>{fail()}" "TypeError" = none := by kernel_rfl

def many := one "subtract" "[]" "TypeError" ++ one "subtract" "() => {}" "TypeError" ++
  one "subtract" "Symbol()" "TypeError" ++ one "subtract" "31n" "TypeError"

example : accepts (buildCase "Instant(1_123n)" many) = some true := by kernel_rfl
example : accepts (buildCase "Instant(1)" many) = some false := by kernel_rfl
example : accepts (buildCase "Duration()" (many ++ one "add" "1" "TypeError")) =
    none := by kernel_rfl
example : accepts (buildCase "PlainTime(12)" (one "with" "{}" "TypeError")) =
    some false := by kernel_rfl

def bags (arg : String) :=
  accepts (buildCase "PlainTime(9)" (
    "[{}, {day:3}, " ++ arg ++ ",].forEach((badObject) => {" ++
    one "add" "badObject" "TypeError" ++ "});"))

example : bags "{nanosecond:4}" = some true := by kernel_rfl
example : bags "{nanoseconds:4}" = some false := by kernel_rfl
example : bags "{}" = some true := by kernel_rfl

def modes (message : String) :=
  accepts (buildCase "PlainYearMonth(2001,3)" (
    "['reject', 'constrain'].forEach((overflow) => {" ++
    "assert.throws(RangeError, () => instance.add({years:2, days:-9},{overflow}), " ++
    message ++ ");});"))

example : modes "`check ${overflow}`" = some true := by kernel_rfl
example : modes "`check ${overflow + ''}`" = none := by kernel_rfl
example : modes "`check ${badObject}`" = none := by kernel_rfl
example : modes "`check ${overflow} ${fail()}`" = none := by kernel_rfl

end JsProof.Test262.TemporalDurationReject.Inspection

#print axioms JsProof.Test262.TemporalDurationReject.empty_array
#print axioms JsProof.Test262.TemporalDurationReject.parent
#print axioms JsProof.Test262.TemporalDurationReject.read
#print axioms JsProof.Test262.TemporalDurationReject.possible
#print axioms JsProof.Test262.TemporalDurationReject.present_iff
#print axioms JsProof.Test262.TemporalDurationReject.access
#print axioms JsProof.Test262.TemporalDurationReject.rejected
#print axioms JsProof.Test262.TemporalDurationReject.wrong_kind
#print axioms JsProof.Test262.TemporalDurationReject.mixed_hours
#print axioms JsProof.Test262.TemporalDurationReject.Context.receiver
#print axioms JsProof.Test262.TemporalDurationReject.Call.zero
#print axioms JsProof.Test262.TemporalDurationReject.primitive_fails
#print axioms JsProof.Test262.TemporalDurationReject.failure
#print axioms JsProof.Test262.TemporalDurationReject.invoke
#print axioms JsProof.Test262.TemporalDurationReject.direct
#print axioms JsProof.Test262.TemporalDurationReject.gather
#print axioms JsProof.Test262.TemporalDurationReject.run
#print axioms JsProof.Test262.TemporalDurationReject.verified
#print axioms JsProof.Test262.TemporalDurationReject.execution
#print axioms JsProof.Test262.TemporalDurationReject.parse
#print axioms JsProof.Test262.TemporalDurationReject.pass
#print axioms JsProof.Test262.TemporalDurationReject.realized
