import Test262TemporalYear
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
namespace JsProof.Test262.TemporalYear.Controls
open Objects.Temporal Objects.Temporal.CalendarYear

def checked (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

def prefixText := "const calendar='roc';const options={overflow:'reject'};const leapYears="
def finishText := r#"for(var year=85;year<96;year++){
  const date=Temporal.PlainDateTime.from({year,month:1,calendar,day:1,hour:12,minute:34});
  assert.sameValue(date.daysInYear,leapYears.includes(year)?366:365);}"#

theorem leap2000 : checked (prefixText ++ "[85,89,93,]\n" ++ finishText) = true := by kernel_rfl
theorem omitted : checked (prefixText ++ "[85,93];" ++ finishText) = false := by kernel_rfl
theorem extras : checked (prefixText ++ "[85,89,92,93];" ++ finishText) = false := by kernel_rfl
theorem hole : checked (prefixText ++ "[85,,89,93];" ++ finishText) = false := by kernel_rfl
theorem asi : checked (prefixText ++ "[85,89,93] " ++ finishText) = false := by kernel_rfl
theorem trailing :
    checked (prefixText ++ "[85,89,93];" ++ finishText ++ "year++;") = false := by kernel_rfl

def clockText (inc zone : String) :=
  "const calendar='coptic';const options={overflow:'reject'};" ++
  "for(var year=1701;year<1712;year" ++ inc ++ "){const date=Temporal.ZonedDateTime.from(" ++
  "{year,month:1,calendar,day:1,hour:12,minute:34,timeZone:'" ++ zone ++ "'});" ++
  "assert.sameValue(date.monthsInYear,13);}"

theorem coptic : checked (clockText "++" "UTC") = true := by kernel_rfl
theorem zone : checked (clockText "++" "Etc/GMT+1") = false := by kernel_rfl
theorem postfixLineBreak : checked (clockText "/*\n*/++" "UTC") = false := by kernel_rfl
theorem century : check ⟨.fixed .gregory,2099,2102,.yearMonth,.leap,.includes []⟩ = true := by kernel_rfl
theorem wrong : check ⟨.fixed .gregory,2099,2102,.yearMonth,.leap,.includes [2100]⟩ = false := by kernel_rfl
theorem order : check ⟨.fixed .japanese,1999,2006,.date,.leap,.includes [2004,2000,2000]⟩ = true := by kernel_rfl
theorem limit : check ⟨.fixed .persian,1501,1503,.date,.months,.literal 12⟩ = false := by kernel_rfl
theorem vacuous : check ⟨.fixed .buddhist,2500,2500,.date,.months,.literal 12⟩ = false := by kernel_rfl
theorem type : check ⟨.fixed .gregory,2000,2001,.date,.leap,.literal 1⟩ = false := by kernel_rfl
theorem saka : Calendar.indian.epoch 1942 = (Date.mk 2020 3 21).epochDays := by kernel_rfl
theorem farvardin : Calendar.persian.epoch 1399 = (Date.mk 2020 3 20).epochDays := by kernel_rfl
theorem muharram : Calendar.civil.epoch 1445 = (Date.mk 2023 7 19).epochDays := by kernel_rfl
theorem tabular : Calendar.tbla.epoch 1445 + 1 = Calendar.civil.epoch 1445 := by kernel_rfl

-- Different offsets give the same leap cycle. Check the absolute day too.
theorem mihret : Calendar.ethiopic.epoch 1963 = (Date.mk 1970 9 11).epochDays := by kernel_rfl
theorem alem : Calendar.ethioaa.epoch 7463 = Calendar.ethiopic.epoch 1963 := by kernel_rfl
theorem distinctStyles : Calendar.ethiopic.epoch 7463 ≠ Calendar.ethioaa.epoch 7463 := by decide

def lunarText (endYear table tail : String) :=
  "const calendar='chinese';const leapYears=" ++ table ++
  ";for(var year=2022;year<" ++ endYear ++ ";year++){" ++
  "const date=Temporal.ZonedDateTime.from({year,month:1,day:1," ++ tail ++ "});" ++
  "assert.sameValue(date.monthsInYear,leapYears.includes(year)?13:12);}"

theorem lunarMidnight : checked (lunarText "2024" "[2023]" "timeZone:'UTC',calendar") :=
  by kernel_rfl
theorem wrongZone : checked (lunarText "2024" "[2023]" "timeZone:'Asia/Shanghai',calendar") =
    false := by kernel_rfl
theorem missingLeap : checked (lunarText "2024" "[]" "timeZone:'UTC',calendar") =
    false := by kernel_rfl
theorem lunarUnobserved : checked (lunarText "2023" "[2023]" "timeZone:'UTC',calendar") :=
  by kernel_rfl
theorem unlisted : check ⟨.lunar .dangi false,1898,1899,.date,.months,.literal 12⟩ = false :=
  by kernel_rfl
theorem lastRow : check ⟨.lunar .chinese false,2100,2101,.date,.leap,.includes []⟩ = false :=
  by kernel_rfl
theorem leapMonth : check ⟨.lunar .hebrew false,5779,5780,.yearMonth,.months,.literal 13⟩ :=
  by kernel_rfl
theorem gregorianClaim : check ⟨.lunar .hebrew false,5779,5780,.date,.days,.literal 365⟩ =
    false := by kernel_rfl
theorem variableDays : check ⟨.lunar .hebrew false,5779,5780,.date,.days,.literal 385⟩ :=
  by kernel_rfl
theorem constantMonths : check ⟨.lunar .umm false,1445,1448,.dateTime,.months,.literal 12⟩ :=
  by kernel_rfl
theorem dayDefaults (d : Date) :
    Civil.Metric.stamp .zoned true d = .zonedUTC (d.epochDays * nsPerDay) := by
  change Payload.zonedUTC (d.epochDays * nsPerDay + 0) = _
  rw [Int.add_zero]

end JsProof.Test262.TemporalYear.Controls
#print axioms JsProof.Test262.TemporalYear.Controls.lunarMidnight
#print axioms JsProof.Test262.TemporalYear.Controls.wrongZone
#print axioms JsProof.Test262.TemporalYear.Controls.missingLeap
#print axioms JsProof.Test262.TemporalYear.Controls.lunarUnobserved
#print axioms JsProof.Test262.TemporalYear.Controls.unlisted
#print axioms JsProof.Test262.TemporalYear.Controls.lastRow
#print axioms JsProof.Test262.TemporalYear.Controls.leapMonth
#print axioms JsProof.Test262.TemporalYear.Controls.gregorianClaim
#print axioms JsProof.Test262.TemporalYear.Controls.variableDays
#print axioms JsProof.Test262.TemporalYear.Controls.constantMonths
#print axioms JsProof.Test262.TemporalYear.Controls.dayDefaults

#print axioms JsProof.Test262.TemporalYear.Controls.mihret
#print axioms JsProof.Test262.TemporalYear.Controls.alem
#print axioms JsProof.Test262.TemporalYear.Controls.distinctStyles

#print axioms JsProof.Test262.TemporalYear.pass
#print axioms JsProof.Test262.TemporalYear.verified
#print axioms JsProof.Test262.TemporalYear.realized
#print axioms JsProof.Test262.TemporalYear.construct
#print axioms JsProof.Test262.TemporalYear.read_result
#print axioms JsProof.Test262.TemporalYear.ordered
#print axioms JsProof.Test262.TemporalYear.all_years
#print axioms JsProof.Test262.TemporalYear.closed
#print axioms JsProof.Test262.TemporalYear.includes
#print axioms JsProof.Test262.TemporalYear.evaluate
#print axioms JsProof.Test262.TemporalYear.constants
#print axioms JsProof.Test262.TemporalYear.Example.live
#print axioms JsProof.Objects.ArraySearch.Dense.includes
#print axioms JsProof.Objects.CountedLoop.counted
#print axioms JsProof.Objects.CountedLoop.checks_iff
#print axioms JsProof.Objects.CountedLoop.exact_increment
#print axioms JsProof.Objects.Temporal.Civil.Metric.roundtrip
#print axioms JsProof.Objects.Temporal.Civil.Metric.located
#print axioms JsProof.Objects.Temporal.Civil.Metric.covers
#print axioms JsProof.Objects.Temporal.Civil.Metric.family
#print axioms JsProof.Objects.Temporal.Civil.Metric.stamped
#print axioms JsProof.Objects.Temporal.Civil.Metric.starts
#print axioms JsProof.Objects.Temporal.Civil.Metric.getter
#print axioms JsProof.Objects.Temporal.CalendarYear.Series.starts
#print axioms JsProof.Objects.Temporal.CalendarYear.total
#print axioms JsProof.Objects.Temporal.CalendarYear.count
#print axioms JsProof.Objects.Temporal.CalendarYear.gregorian
#print axioms JsProof.Objects.Temporal.CalendarYear.persian
#print axioms JsProof.Objects.Temporal.CalendarYear.span
#print axioms JsProof.Objects.Temporal.CalendarYear.next
#print axioms JsProof.Objects.Temporal.CalendarYear.distance
#print axioms JsProof.Objects.Temporal.CalendarYear.unique
#print axioms JsProof.Objects.Temporal.CalendarYear.getter
#print axioms JsProof.Objects.Temporal.CalendarYear.local_day
#print axioms JsProof.Objects.Temporal.CalendarYear.starts
#print axioms JsProof.Objects.Temporal.CalendarYear.residues
#print axioms JsProof.Test262.TemporalYear.Controls.leap2000
#print axioms JsProof.Test262.TemporalYear.Controls.omitted
#print axioms JsProof.Test262.TemporalYear.Controls.extras
#print axioms JsProof.Test262.TemporalYear.Controls.hole
#print axioms JsProof.Test262.TemporalYear.Controls.asi
#print axioms JsProof.Test262.TemporalYear.Controls.trailing
#print axioms JsProof.Test262.TemporalYear.Controls.coptic
#print axioms JsProof.Test262.TemporalYear.Controls.zone
#print axioms JsProof.Test262.TemporalYear.Controls.postfixLineBreak
#print axioms JsProof.Test262.TemporalYear.Controls.century
#print axioms JsProof.Test262.TemporalYear.Controls.wrong
#print axioms JsProof.Test262.TemporalYear.Controls.order
#print axioms JsProof.Test262.TemporalYear.Controls.limit
#print axioms JsProof.Test262.TemporalYear.Controls.vacuous
#print axioms JsProof.Test262.TemporalYear.Controls.type
#print axioms JsProof.Test262.TemporalYear.Controls.saka
#print axioms JsProof.Test262.TemporalYear.Controls.farvardin
#print axioms JsProof.Test262.TemporalYear.Controls.muharram
#print axioms JsProof.Test262.TemporalYear.Controls.tabular
