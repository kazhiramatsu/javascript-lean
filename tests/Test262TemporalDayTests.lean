import Test262TemporalDayFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.TemporalDay.Control
open Objects.Temporal Objects.Temporal.Civil

def accepts (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

def start (system : String) :=
  "const calendar='" ++ system ++ "'; const options={overflow:'reject'};"

def date (id year : String) :=
  "const " ++ id ++ "=Temporal.PlainDate.from({year:" ++ year ++ ",monthCode:'M01',day:31,calendar},options);"

def day (receiver expectedYear expectedDay policy : String) :=
  "TemporalHelpers.assertPlainDate(" ++ receiver ++ ".with({monthCode:'M02'}" ++ policy ++ ")," ++
    expectedYear ++ ",2,'M02'," ++ expectedDay ++ ",'ok','ce'," ++ expectedYear ++ ");"

def thrown (name policy kind : String) :=
  "assert.throws(" ++ kind ++ ",function(){ " ++ name ++ ".with({monthCode:'M02'}" ++
    policy ++ "); },'limit');"

def two := start "gregory" ++ date "earlier" "2000" ++ date "later" "2100"

theorem unchanged : accepts (two ++ day "later" "2100" "28" "" ++
    thrown "earlier" ",options" "RangeError" ++ day "earlier" "2000" "29" "") = true := by kernel_rfl
theorem wrongPolicy : accepts (two ++ day "later" "2100" "28" ",options") = false := by kernel_rfl
theorem wrongReceiver : accepts (two ++ day "later" "2000" "29" "") = false := by kernel_rfl
theorem wrongDay : accepts (two ++ day "later" "2100" "29" "") = false := by kernel_rfl
theorem implicitConstrain : accepts (two ++ thrown "later" "" "RangeError") = false := by kernel_rfl
theorem wrongConstructor : accepts (two ++ thrown "later" ",options" "TypeError") = false := by kernel_rfl
theorem duplicate : accepts (two ++ date "later" "2001" ++ day "later" "2001" "28" "") = false := by kernel_rfl
theorem shadow : accepts (two ++ date "calendar" "2001" ++ day "earlier" "2000" "29" "") = false := by kernel_rfl
theorem tdz : accepts (start "gregory" ++ date "x" "2002" ++ day "y" "2008" "29" "" ++
    date "y" "2008") = false := by kernel_rfl

def intercalary (code day : String) :=
  start "hebrew" ++
  "const x=Temporal.PlainDate.from({year:5784,monthCode:'M05L',day:30,calendar},options);" ++
  "TemporalHelpers.assertPlainDate(x.with({year:5785}),5785,6,'" ++ code ++ "'," ++ day ++ ",'ok','am',5785);" ++
  "assert.throws(RangeError,function(){x.with({year:5785},options);},'bad');"

theorem moveForward : accepts (intercalary "M06" "29") = true := by kernel_rfl
theorem staleCode : accepts (intercalary "M05L" "29") = false := by kernel_rfl
theorem staleDay : accepts (intercalary "M06" "30") = false := by kernel_rfl

def month (year code : String) :=
  start "chinese" ++
  "const x=Temporal.PlainYearMonth.from({year:2023,monthCode:'M02L',calendar},options);" ++
  "TemporalHelpers.assertPlainYearMonth(x.with({year:" ++ year ++ "})," ++ year ++
    ",2,'" ++ code ++ "','ok',undefined,undefined,null);"

theorem moveBack : accepts (month "2024" "M02") = true := by kernel_rfl
theorem unsupported : accepts (month "2200" "M02") = false := by kernel_rfl
theorem malformed : accepts (two ++ day "later" "2100" "28" "" ++ "x();") = false := by kernel_rfl

def parsedItems : List String → Option (List Fragments.Item)
  | [] => some []
  | x::xs => do return (← Fragments.read .date x) :: (← parsedItems xs)

def pieces (items : List String) :=
  ((parsedItems items).bind (Fragments.assemble .date)).any check

theorem boundaries : pieces [start "gregory",date "x" "1900" ++ " // receiver",
    thrown "x" ",options" "RangeError" ++ "\n// trailing\n"] = true := by kernel_rfl
theorem gap : pieces [start "gregory",date "x" "1900","return;",
    day "x" "1900" "28" ""] = false := by kernel_rfl
theorem missingHeader : pieces [date "x" "1900",day "x" "1900" "28" ""] = false := by kernel_rfl
theorem trailingCode : pieces [start "gregory",date "x" "1900",
    day "x" "1900" "28" "" ++ "\nx"] = false := by kernel_rfl

end JsProof.Test262.TemporalDay.Control

#print axioms JsProof.Objects.Temporal.Civil.Selection.inBounds
#print axioms JsProof.Objects.Temporal.Civil.Selection.tooLarge
#print axioms JsProof.Objects.Temporal.Civil.Selected.missing
#print axioms JsProof.Objects.Temporal.Civil.selected
#print axioms JsProof.Objects.Temporal.Civil.regulate
#print axioms JsProof.Objects.Temporal.Civil.applied

#print axioms JsProof.Test262.TemporalDay.declare
#print axioms JsProof.Test262.TemporalDay.bound.read
#print axioms JsProof.Test262.TemporalDay.Pending.start
#print axioms JsProof.Test262.TemporalDay.Extension.trans
#print axioms JsProof.Test262.TemporalDay.same
#print axioms JsProof.Test262.TemporalDay.grow
#print axioms JsProof.Test262.TemporalDay.State.extend
#print axioms JsProof.Test262.TemporalDay.State.add
#print axioms JsProof.Test262.TemporalDay.construct
#print axioms JsProof.Test262.TemporalDay.step
#print axioms JsProof.Test262.TemporalDay.execute
#print axioms JsProof.Test262.TemporalDay.verified
#print axioms JsProof.Test262.TemporalDay.pass
#print axioms JsProof.Test262.TemporalDay.Fragments.pass
#print axioms JsProof.Test262.TemporalDay.Control.unchanged
#print axioms JsProof.Test262.TemporalDay.Control.wrongPolicy
#print axioms JsProof.Test262.TemporalDay.Control.wrongReceiver
#print axioms JsProof.Test262.TemporalDay.Control.wrongDay
#print axioms JsProof.Test262.TemporalDay.Control.implicitConstrain
#print axioms JsProof.Test262.TemporalDay.Control.wrongConstructor
#print axioms JsProof.Test262.TemporalDay.Control.duplicate
#print axioms JsProof.Test262.TemporalDay.Control.shadow
#print axioms JsProof.Test262.TemporalDay.Control.tdz
#print axioms JsProof.Test262.TemporalDay.Control.moveForward
#print axioms JsProof.Test262.TemporalDay.Control.staleCode
#print axioms JsProof.Test262.TemporalDay.Control.staleDay
#print axioms JsProof.Test262.TemporalDay.Control.moveBack
#print axioms JsProof.Test262.TemporalDay.Control.unsupported
#print axioms JsProof.Test262.TemporalDay.Control.malformed
#print axioms JsProof.Test262.TemporalDay.Control.boundaries
#print axioms JsProof.Test262.TemporalDay.Control.gap
#print axioms JsProof.Test262.TemporalDay.Control.missingHeader
#print axioms JsProof.Test262.TemporalDay.Control.trailingCode
