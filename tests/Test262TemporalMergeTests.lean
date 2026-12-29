import Test262TemporalMerge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.TemporalMerge.Control
open Objects.Temporal Objects.Temporal.Civil

def accepts (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

def boundary (era : String) (date : Nat) :=
  "const options = {overflow:'reject'}; " ++
  "const instance = Temporal.PlainDate.from({year:2019, month:4, day:30, calendar:'japanese'},options);" ++
  "TemporalHelpers.assertPlainDate(instance,2019,4,'M04',30,'a','heisei',31);" ++
  "TemporalHelpers.assertPlainDate(instance.with({day:1,monthCode:'M05'},options),2019,5,'M05'," ++
  toString date ++ ",'b','" ++ era ++ "',1);" ++
  "assert.throws(TypeError,()=>instance.with({era:'reiwa'}),'c',);"

theorem transition : accepts (boundary "reiwa" 1) = true := by kernel_rfl
theorem retainedEra : accepts (boundary "heisei" 1) = false := by kernel_rfl
theorem wrongDay : accepts (boundary "reiwa" 2) = false := by kernel_rfl

def leapMonth (ordinal : Nat) (ref : String) :=
  "const options={overflow:'reject'};const instance=Temporal.PlainYearMonth.from(" ++
  "{year:5783,monthCode:'M07',calendar:'hebrew'},options);" ++
  "TemporalHelpers.assertPlainYearMonth(instance,5783,7,'M07','a','am',5783,null);" ++
  "TemporalHelpers.assertPlainYearMonth(instance.with({year:5784},options),5784," ++
  toString ordinal ++ ",'M07','b','am',5784" ++ ref ++ ");"

theorem inserted : accepts (leapMonth 8 ",null") = true := by kernel_rfl
theorem wrongOrdinal : accepts (leapMonth 7 ",null") = false := by kernel_rfl
theorem wrongReference : accepts (leapMonth 8 "") = false := by kernel_rfl

def event (edit : String) (view : String) :=
  "const options={overflow:'reject'};const instance=Temporal.ZonedDateTime.from(" ++
  "{year:2024,month:4,day:2,hour:12,minute:34,timeZone:'UTC',calendar:'gregory'},options);" ++
  "TemporalHelpers.assertPlainDateTime(instance.toPlainDateTime(),2024,4,'M04',2,12,34,0,0,0,0,'a','ce',2024);" ++
  "TemporalHelpers.assertPlainDateTime(instance.with({" ++ edit ++ "},options).toPlainDateTime()," ++
  view ++ ",'b','bce',2);"

def bc := "-1,4,'M04',2,12,34,0,0,0,0"

theorem negative : accepts (event "era:'bce',eraYear:2" bc) = true := by kernel_rfl
theorem conflict : accepts (event "era:'bce',eraYear:2,year:0" bc) = false := by kernel_rfl
theorem duplicate : accepts (event "year:0,year:-1" bc) = false := by kernel_rfl
theorem staleClock : accepts (event "year:-1" "-1,4,'M04',2,0,0,0,0,0,0") = false := by kernel_rfl
theorem inconsistentMonth : accepts (event "year:-1,month:4,monthCode:'M08'" bc) = false := by kernel_rfl
theorem invalidLeap : accepts (event "year:-1,monthCode:'M04L'" bc) = false := by kernel_rfl
theorem effect : accepts (event "get year(){return -1}" bc) = false := by kernel_rfl

def lunar (year : Nat) (subject : String) (error : String) :=
  "const options={overflow:'reject'};const instance=Temporal.PlainDateTime.from(" ++
  "{year:" ++ toString year ++ ",month:1,day:2,hour:12,minute:34,calendar:'dangi'},options);" ++
  "TemporalHelpers.assertPlainDateTime(instance," ++ toString year ++ ",1,'M01',2,12,34,0,0,0,0,'init');" ++
  "assert.throws(" ++ error ++ ",()=>" ++ subject ++ ".with({eraYear:4,era:'ad'}),'bad',);"

theorem noEra : accepts (lunar 1981 "instance" "TypeError") = true := by kernel_rfl
theorem uncharted : accepts (lunar 2101 "instance" "TypeError") = false := by kernel_rfl
theorem wrongReceiver : accepts (lunar 1981 "other" "TypeError") = false := by kernel_rfl
theorem wrongError : accepts (lunar 1981 "instance" "RangeError") = false := by kernel_rfl

theorem china2018 : ((Civil.System.chinese.plan 2018).bind fun z =>
    CalendarMonth.width z.widths 8) = some 30 := by kernel_rfl
theorem korea2017 : ((Civil.System.dangi.plan 2017).bind fun z =>
    z.ordinal ⟨5,true⟩) = some 6 := by kernel_rfl
theorem different2017 : ((Civil.System.chinese.plan 2017).bind fun z =>
    z.ordinal ⟨5,true⟩) = none := by kernel_rfl

end JsProof.Test262.TemporalMerge.Control

#print axioms JsProof.Objects.Temporal.Civil.count
#print axioms JsProof.Objects.Temporal.Civil.month_count
#print axioms JsProof.Objects.Temporal.Civil.roundtrip
#print axioms JsProof.Objects.Temporal.Civil.compatible
#print axioms JsProof.Objects.Temporal.Civil.position
#print axioms JsProof.Objects.Temporal.Civil.located
#print axioms JsProof.Objects.Temporal.Civil.back
#print axioms JsProof.Objects.Temporal.Civil.code_of_ordinal
#print axioms JsProof.Objects.Temporal.Civil.mid_year
#print axioms JsProof.Objects.Temporal.Civil.replace_month
#print axioms JsProof.Objects.Temporal.Civil.replace_code
#print axioms JsProof.Objects.Temporal.Civil.keep_both
#print axioms JsProof.Objects.Temporal.Civil.replace_year
#print axioms JsProof.Objects.Temporal.Civil.replace_era
#print axioms JsProof.Objects.Temporal.Civil.needs_era
#print axioms JsProof.Objects.Temporal.Civil.needs_eraYear
#print axioms JsProof.Objects.Temporal.Civil.absent_era
#print axioms JsProof.Objects.Temporal.Civil.reiwa
#print axioms JsProof.Objects.Temporal.Civil.heisei
#print axioms JsProof.Objects.Temporal.Civil.resolve
#print axioms JsProof.Objects.Temporal.Civil.Resolved.read
#print axioms JsProof.Objects.Temporal.Civil.created
#print axioms JsProof.Objects.Temporal.Civil.changed
#print axioms JsProof.Objects.Temporal.Civil.localClock

#print axioms JsProof.Test262.TemporalMerge.pass
#print axioms JsProof.Test262.TemporalMerge.verified
#print axioms JsProof.Test262.TemporalMerge.bindings
#print axioms JsProof.Test262.TemporalMerge.initial
#print axioms JsProof.Test262.TemporalMerge.runs
#print axioms JsProof.Test262.TemporalMerge.step
#print axioms JsProof.Test262.TemporalMerge.observed
#print axioms JsProof.Test262.TemporalMerge.reference_day
#print axioms JsProof.Test262.TemporalMerge.projection
#print axioms JsProof.Test262.TemporalMerge.At.method
#print axioms JsProof.Test262.TemporalMerge.At.enter
#print axioms JsProof.Test262.TemporalMerge.allocated
#print axioms JsProof.Test262.TemporalMerge.reads
#print axioms JsProof.Test262.TemporalMerge.lookup
#print axioms JsProof.Test262.TemporalMerge.OptionAt.read
#print axioms JsProof.Test262.TemporalMerge.Example.live
#print axioms JsProof.Test262.TemporalMerge.Control.transition
#print axioms JsProof.Test262.TemporalMerge.Control.retainedEra
#print axioms JsProof.Test262.TemporalMerge.Control.wrongDay
#print axioms JsProof.Test262.TemporalMerge.Control.inserted
#print axioms JsProof.Test262.TemporalMerge.Control.wrongOrdinal
#print axioms JsProof.Test262.TemporalMerge.Control.wrongReference
#print axioms JsProof.Test262.TemporalMerge.Control.negative
#print axioms JsProof.Test262.TemporalMerge.Control.conflict
#print axioms JsProof.Test262.TemporalMerge.Control.duplicate
#print axioms JsProof.Test262.TemporalMerge.Control.staleClock
#print axioms JsProof.Test262.TemporalMerge.Control.inconsistentMonth
#print axioms JsProof.Test262.TemporalMerge.Control.invalidLeap
#print axioms JsProof.Test262.TemporalMerge.Control.effect
#print axioms JsProof.Test262.TemporalMerge.Control.noEra
#print axioms JsProof.Test262.TemporalMerge.Control.uncharted
#print axioms JsProof.Test262.TemporalMerge.Control.wrongReceiver
#print axioms JsProof.Test262.TemporalMerge.Control.wrongError
#print axioms JsProof.Test262.TemporalMerge.Control.china2018
#print axioms JsProof.Test262.TemporalMerge.Control.korea2017
#print axioms JsProof.Test262.TemporalMerge.Control.different2017
