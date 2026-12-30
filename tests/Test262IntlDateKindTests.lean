import Test262IntlDateKind

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 580000
namespace JsProof.Test262.IntlDateKind.Checks
open Objects Values
open Intl.DateKind (marks receiver conflict supported)
open Intl.Options (ascii)
open Temporal (Family)

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none

def clock (year : String) := "new Temporal.PlainDate(" ++ year ++ ",4,16)"
def allPairs (stamp x y : String) :=
  "const us = new Intl.DateTimeFormat('en-US');const instances={date:new Date(" ++
  stamp ++ "),instant:new Temporal.Instant(89n),plaindate:" ++ clock "2004" ++
  ",plaindatetime:new Temporal.PlainDateTime(2001,4,2),plainmonthday:new Temporal.PlainMonthDay(6,7)," ++
  "plaintime:new Temporal.PlainTime(17,4),plainyearmonth:new Temporal.PlainYearMonth(2003,11)," ++
  "zoneddatetime:new Temporal.ZonedDateTime(-10n,'UTC')};" ++
  "Object.entries(instances).forEach(([typeName,instance])" ++ x ++
  "=>{Object.entries(instances).forEach(([anotherTypeName,anotherInstance])=>{" ++
  "if(typeName " ++ y ++ " anotherTypeName){assert.throws(TypeError,()=>{" ++
  "us.formatRangeToParts(instance,anotherInstance);},'formatRange: bad arguments ('+" ++
  "typeName+' and '+anotherTypeName+')');}});});"

def counterCall (m first second : String) :=
  "assert.throws(TypeError,function(){dtf." ++ m ++ "(" ++ first ++ "," ++ second ++ ");});"

def measured (line second : String) :=
  "var callCount=0;var invalidDateValue={valueOf(){callCount+=1;return " ++ line ++
  "NaN;}};var objects=[" ++ clock "2011" ++ ",new Temporal.PlainDateTime(2020,2,29)," ++
  "new Temporal.PlainTime(8),new Temporal.PlainYearMonth(2011,3),new Temporal.PlainMonthDay(8,4)," ++
  "new Temporal.ZonedDateTime(98n,'UTC'),new Temporal.Instant(1n),];" ++
  "var dtf=new Intl.DateTimeFormat();for(var i=0;i<objects.length;++i){var object=objects[i];" ++
  "assert.sameValue(callCount,i*2);" ++ counterCall "formatRange" "invalidDateValue" "object" ++
  "assert.sameValue(callCount,i*2+1);" ++ counterCall second "object" "invalidDateValue" ++
  "assert.sameValue(callCount,i*2+2);}"

example : (decode (allPairs "99" "" "!==")).map verify = some true := by kernel_rfl
example : (decode (allPairs "8640000000000001" "" "!==")).map verify = some false := by kernel_rfl
example : decode (allPairs "0" "/*\n*/" "!==") = none := by kernel_rfl
example : decode (allPairs "0" "" "===") = none := by kernel_rfl
example : (decode (measured "/*ok*/" "formatRange")).map verify = some true := by kernel_rfl
example : decode (measured "/*\n*/" "formatRange") = none := by kernel_rfl
example : decode (measured "" "formatRangeToParts") = none := by kernel_rfl

example : present ⟨.zonedDateTime,[.big 21,.text america]⟩ = true := by kernel_rfl
example : present ⟨.zonedDateTime,[.big 21,.text (ascii "Invalid/Place")]⟩ = false :=
    by kernel_rfl
example : present ⟨.date,[.integer 2021,.integer 2,.integer 29]⟩ = false := by kernel_rfl
example : present ⟨.instant,[.integer 2]⟩ = false := by kernel_rfl
example : supported marks (receiver .duration) = false := by kernel_rfl
example : conflict marks (receiver .date) (receiver .dateTime) = true := by kernel_rfl
example : conflict marks (receiver .date) (receiver .date) = false := by kernel_rfl
example : conflict marks date (receiver .zonedDateTime) = true := by kernel_rfl

-- The general comparison is a slot-inclusion test. It is symmetric for
-- our one-slot instances, not for hypothetical objects with two slots.
def multiple : Temporal.Slots := fun i f =>
  decide (f = .date) || (decide (i = 3) && decide (f = .time))
example : conflict multiple (.object 2) (.object 3) = false := by kernel_rfl
example : conflict multiple (.object 3) (.object 2) = true := by kernel_rfl

example : Rejected false 0 9 (receiver .instant) user 10 := beforeUser (by decide) _
example : ¬ Rejected false 0 9 (receiver .instant) user 9 := by
  intro wrong
  have actual : Rejected false 0 9 (receiver .instant) user 10 := beforeUser (by decide) _
  have contradiction := (actual Unit (fun _ _ _ => none)).symm.trans (wrong Unit (fun _ _ _ => none))
  have h := congrArg (fun out => out.map (fun val => val.2.extra)) contradiction
  cases h

#print axioms JsProof.Test262.IntlDateKind.passBoth
#print axioms JsProof.Objects.Intl.DateKind.rejects_iff
#print axioms JsProof.Objects.Intl.DateKind.firstThrows
#print axioms JsProof.Objects.Intl.DateKind.secondThrows
#print axioms JsProof.Objects.Intl.EntryPairs.visited
#print axioms JsProof.Test262.IntlDateKind.Grid.covered
#print axioms JsProof.Test262.IntlDateKind.Counter.complete
end JsProof.Test262.IntlDateKind.Checks
