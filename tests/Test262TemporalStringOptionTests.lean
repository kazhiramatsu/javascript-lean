import Test262TemporalStringOption
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption.Control

private def run (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  return check p

private def call (field answer fn assertion : String) (arrow := "=>") :=
  "TemporalHelpers.checkStringOptionWrongType('" ++ field ++ "','" ++ answer ++
    "',(" ++ field ++ ")" ++ arrow ++ fn ++ ",(result,descr)=>" ++ assertion ++ ",);"

private def instant (n expected : String) (field := "smallestUnit") (answer := "microsecond")
    (bag := "smallestUnit") (arrow := "=>") (rest := "") :=
  run ("const instant=new Temporal.Instant(" ++ n ++ ");" ++
    call field answer ("instant.round({" ++ bag ++ "})")
      ("assert.sameValue(result.epochNanoseconds," ++ expected ++ ",descr)") arrow ++ rest)

theorem tie : instant "1_500n" "2000n" = some true := by kernel_rfl
theorem before_epoch : instant "-1500n" "-1000n" = some true := by kernel_rfl
theorem wrong_rounding : instant "1500n" "1000n" = some false := by kernel_rfl
theorem zero_wrong_type : instant "0n" "0" = none := by kernel_rfl
theorem constructor_fails : instant "1500" "2000n" = some false := by kernel_rfl
theorem invalid_reply : instant "1n" "0n" "smallestUnit" "nan" = some false := by kernel_rfl
theorem trunc : instant "1999n" "1000n" "roundingMode" "trunc"
    "smallestUnit:'microsecond',roundingMode" = some true := by kernel_rfl
theorem missing_unit : instant "0n" "0n" "roundingMode" "trunc" "roundingMode" =
    some false := by kernel_rfl
theorem mismatch : instant "0n" "0n" "smallestUnit" "hour" "roundingMode" = none := by kernel_rfl
theorem duplicate : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit:'day',smallestUnit" =
    some false := by kernel_rfl
theorem newline : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit" "/*\n*/=>" =
    none := by kernel_rfl
theorem trailing : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit" "=>" "f();" =
    none := by kernel_rfl

private def date (who what result : String) :=
  run ("const earlier=new Temporal.PlainDate(1984,4,1);const later=new Temporal.PlainDate(1986,5,3);" ++
    call "smallestUnit" "year" (who ++ ".since(" ++ what ++ ",{smallestUnit})")
      ("TemporalHelpers.assertDuration(result," ++ result ++ ",0,0,0,0,0,0,0,0,0,descr)"))

theorem forward : date "later" "earlier" "2" = some true := by kernel_rfl
theorem reversed : date "earlier" "later" "-2" = some true := by kernel_rfl
theorem wrong_sign : date "earlier" "later" "2" = some false := by kernel_rfl
theorem same_binding : date "earlier" "earlier" "0" = none := by kernel_rfl

private def precise (ctor earlier later largest fields : String) :=
  run ("const earlier=new Temporal." ++ ctor ++ "(" ++ earlier ++ ");" ++
    "const later=new Temporal." ++ ctor ++ "(" ++ later ++ ");" ++
    call "largestUnit" largest "earlier.until(later,{largestUnit})"
      ("TemporalHelpers.assertDuration(result," ++ fields ++ ",descr)"))

theorem leap : precise "PlainDate" "2024,2,29" "2025,2,28" "year" "0,11,0,30,0,0,0,0,0,0" =
    some true := by kernel_rfl
theorem before_constrain : precise "PlainDate" "2024,2,29" "2025,2,28" "year" "1,0,0,0,0,0,0,0,0,0" =
    some false := by kernel_rfl
theorem end_of_month : precise "PlainDate" "1999,6,30" "1999,5,31" "year" "0,0,0,-30,0,0,0,0,0,0" =
    some true := by kernel_rfl
theorem elapsed : precise "PlainDateTime" "2022,5,31,23,10" "2022,7,1,0,10" "year" "0,0,0,30,1,0,0,0,0,0" =
    some true := by kernel_rfl
theorem midnight : precise "ZonedDateTime" "0n,'UTC'" "86400000000001n,'UTC'" "year" "0,0,0,1,0,0,0,0,0,1" =
    some true := by kernel_rfl
theorem other_zone : precise "ZonedDateTime" "0n,'UTC'" "0n,'+01:00'" "year" "0,0,0,0,0,0,0,0,0,0" =
    some false := by kernel_rfl
theorem year_month : precise "PlainYearMonth" "2000,8" "1999,2" "month" "0,-18,0,0,0,0,0,0,0,0" =
    some true := by kernel_rfl
theorem finest : precise "Instant" "1n" "3600000002004n" "hour" "0,0,0,0,1,0,0,0,2,3" =
    some true := by kernel_rfl
theorem illegal : precise "PlainTime" "12,34" "12,34" "year" "0,0,0,0,0,0,0,0,0,0" =
    some false := by kernel_rfl

private def printed (value field reply bag s : String) :=
  run ("const time=new Temporal." ++ value ++ ";" ++ call field reply
    ("time.toString({" ++ bag ++ "})") ("assert.sameValue(result,'" ++ s ++ "',descr)"))

theorem trim :
    printed "PlainDateTime(1999,12,31,0,0,0,0,40)" "calendarName" "auto" "calendarName"
      "1999-12-31T00:00:00.00004" = some true := by kernel_rfl
theorem padding :
    printed "Instant(1000n)" "smallestUnit" "microsecond" "smallestUnit"
      "1970-01-01T00:00:00.000001Z" = some true := by kernel_rfl
theorem no_padding :
    printed "Instant(0n)" "smallestUnit" "microsecond" "smallestUnit"
      "1970-01-01T00:00:00Z" = some false := by kernel_rfl
theorem utc_display :
    printed "ZonedDateTime(0n,'UTC','iso8601')" "calendarName" "auto" "calendarName"
      "1970-01-01T00:00:00+00:00[UTC]" = some true := by kernel_rfl
theorem other_calendar :
    printed "ZonedDateTime(0n,'UTC','gregory')" "calendarName" "auto" "calendarName"
      "1970-01-01T00:00:00+00:00[UTC]" = some false := by kernel_rfl
theorem displayed_month :
    printed "PlainYearMonth(1,2,'iso8601')" "calendarName" "auto" "calendarName"
      "0001-02" = some true := by kernel_rfl
theorem unbalanced :
    printed "Duration(0,0,0,0,2,0,3,0,0,999)" "roundingMode" "trunc"
      "smallestUnit:'microsecond',roundingMode" "PT2H3.000000S" = some true := by kernel_rfl

private def hours (duration expected : String) :=
  run ("const duration=new Temporal.Duration(" ++ duration ++ ");" ++
    call "unit" "hour" "duration.total({unit})" ("assert.sameValue(result," ++ expected ++ ",descr)"))

theorem one_day_back : hours "0,0,0,-1" "-24" = some true := by kernel_rfl
theorem extra_minute : hours "0,0,0,0,1,1" "1" = some false := by kernel_rfl
theorem relative_missing : hours "0,1" "720" = some false := by kernel_rfl

private def balanced (n : String) :=
  run ("const duration=new Temporal.Duration(0,0,0,0,2,3); " ++
    call "largestUnit" "minute" "duration.round({largestUnit})"
       ("TemporalHelpers.assertDuration(result,0,0,0,0,0," ++ n ++ ",0,0,0,0,descr)"))

theorem full_minutes : balanced "123" = some true := by kernel_rfl
theorem just_minutes : balanced "3" = some false := by kernel_rfl

private def changed (value amount op expected : String) (reply := "constrain") :=
  run ("const date=new Temporal." ++ value ++ ";const duration=new Temporal.Duration(" ++ amount ++ ");" ++
    call "overflow" reply ("date." ++ op ++ "(duration,{overflow})") (expected ++ ",descr)"))

theorem leap_then_one :
    changed "PlainDate(2000,1,31)" "0,1,0,1" "add" "TemporalHelpers.assertPlainDate(result,2000,3,'M03',1"
      = some true := by kernel_rfl
theorem leap_then_wrong :
    changed "PlainDate(2000,1,31)" "0,1,0,1" "add" "TemporalHelpers.assertPlainDate(result,2000,3,'M03',2"
      = some false := by kernel_rfl
theorem backwards :
    changed "PlainDateTime(1999,3,31,2)" "0,1,0,1,3" "subtract"
      "TemporalHelpers.assertPlainDateTime(result,1999,2,'M02',26,23,0,0,0,0,0"
      = some true := by kernel_rfl
theorem week_and_day :
    changed "ZonedDateTime(0n,'UTC')" "0,0,1,1" "subtract"
      "assert.sameValue(result.epochNanoseconds,-691200000000000n" = some true := by kernel_rfl
theorem day_truncated :
    changed "PlainDate(2024,1,3)" "0,0,0,0,-47" "add"
      "TemporalHelpers.assertPlainDate(result,2024,1,'M01',2" = some true := by kernel_rfl
theorem rejected_month :
    changed "PlainDate(2023,1,31)" "0,1" "add"
      "TemporalHelpers.assertPlainDate(result,2023,2,'M02',28" "reject" = some false := by kernel_rfl
theorem year_month_only :
    changed "PlainYearMonth(1999,12)" "0,2" "add"
      "TemporalHelpers.assertPlainYearMonth(result,2000,2,'M02'" = some true := by kernel_rfl
theorem year_month_days :
    changed "PlainYearMonth(1999,12)" "0,2,0,1" "add"
      "TemporalHelpers.assertPlainYearMonth(result,2000,2,'M02'" = some false := by kernel_rfl

private def fail (arg : String) (error := "RangeError") :=
  "assert.throws(" ++ error ++ ",()=>yearmonth.add(duration,{overflow:" ++ arg ++ "}),'-');"

private def inlineCase (mode := "TypeError") (label := "call") (method := "add") :=
  run ("const yearmonth=new Temporal.PlainYearMonth(1990,4);const duration=new Temporal.Duration(0,1);" ++
    fail "null" ++ fail "true" ++ fail "false" ++ fail "Symbol()" mode ++
    fail "2" ++ fail "2n" ++ fail "{}" ++
    "const expected=['get overflow.toString','" ++ label ++ " overflow.toString',];" ++
    "const actual=[];const observer=TemporalHelpers.toPrimitiveObserver(actual,'constrain','overflow');" ++
    "const result=yearmonth." ++ method ++ "(duration,{overflow:observer});" ++
    "TemporalHelpers.assertPlainYearMonth(result,1990,5,'M05','object with toString');" ++
    "assert.compareArray(actual,expected,'order of operations');")

theorem explicit_calls : inlineCase "TypeError" = some true := by kernel_rfl
theorem explicit_fault : inlineCase "RangeError" = none := by kernel_rfl
theorem explicit_order : inlineCase "TypeError" "get" = none := by kernel_rfl
theorem explicit_direction : inlineCase "TypeError" "call" "subtract" = none := by kernel_rfl

private def fieldCase (date key value helper : String) :=
  run ("const date=new Temporal." ++ date ++ ";" ++
    call "overflow" "constrain" ("date.with({" ++ key ++ ":" ++ value ++ "},{overflow})")
      ("TemporalHelpers." ++ helper ++ ",descr)"))

theorem reapply_constrain :
    fieldCase "PlainDate(1900,1,31)" "month" "2" "assertPlainDate(result,1900,2,'M02',28"
      = some true := by kernel_rfl
theorem partial_invalid :
    fieldCase "PlainDate(1900,1,31)" "month" "0" "assertPlainDate(result,1900,1,'M01',31"
      = some false := by kernel_rfl
theorem preserve_hour :
    fieldCase "PlainTime(12)" "minute" "67" "assertPlainTime(result,12,59,0,0,0,0"
      = some true := by kernel_rfl
theorem patch_utc :
    run ("const datetime=new Temporal.ZonedDateTime(0n,'UTC');" ++
      call "offset" "prefer" "datetime.with({hour:1},{offset})"
        "assert.sameValue(result.epochNanoseconds,3600000000000n,descr)") = some true := by kernel_rfl
theorem interpret_zone :
    run ("const datetime=new Temporal.PlainDateTime(1970,1,1);" ++
      call "disambiguation" "compatible" "datetime.toZonedDateTime('UTC',{disambiguation})"
        "assert.sameValue(result.epochNanoseconds,0n,descr)") = some true := by kernel_rfl
theorem reject_zone :
    run ("const datetime=new Temporal.PlainDateTime(1970,1,1);" ++
      call "disambiguation" "compatible" "datetime.toZonedDateTime('Europe/Paris',{disambiguation})"
        "assert.sameValue(result.epochNanoseconds,0n,descr)") = none := by kernel_rfl

end JsProof.Test262.TemporalStringOption.Control

#print axioms JsProof.Objects.Temporal.CoerceOption.no_hook
#print axioms JsProof.Objects.Temporal.CoerceOption.object_string
#print axioms JsProof.Objects.Temporal.CoerceOption.observed
#print axioms JsProof.Objects.Temporal.CoerceOption.converts
#print axioms JsProof.Objects.Temporal.CoerceOption.run
#print axioms JsProof.Objects.Temporal.CoerceOption.distinct
#print axioms JsProof.Objects.Temporal.CoerceOption.parent
#print axioms JsProof.Objects.Temporal.CoerceOption.seen
#print axioms JsProof.Objects.Temporal.CoerceOption.valid
#print axioms JsProof.Objects.Temporal.CoerceOption.before
#print axioms JsProof.Objects.Temporal.CoerceOption.effects
#print axioms JsProof.Objects.Temporal.CoerceOption.stops
#print axioms JsProof.Objects.Temporal.CoerceOption.failed
#print axioms JsProof.Objects.Temporal.CoerceOption.accepted
#print axioms JsProof.Test262.TemporalStringOption.member
#print axioms JsProof.Test262.TemporalStringOption.checked
#print axioms JsProof.Test262.TemporalStringOption.Computes.valid
#print axioms JsProof.Test262.TemporalStringOption.supply
#print axioms JsProof.Test262.TemporalStringOption.projection
#print axioms JsProof.Test262.TemporalStringOption.visible
#print axioms JsProof.Test262.TemporalStringOption.suppliedValue
#print axioms JsProof.Test262.TemporalStringOption.Bound.later
#print axioms JsProof.Test262.TemporalStringOption.Bound.ready
#print axioms JsProof.Test262.TemporalStringOption.setup
#print axioms JsProof.Test262.TemporalStringOption.operand
#print axioms JsProof.Test262.TemporalStringOption.enter
#print axioms JsProof.Test262.TemporalStringOption.throws
#print axioms JsProof.Test262.TemporalStringOption.walk
#print axioms JsProof.Test262.TemporalStringOption.errors
#print axioms JsProof.Test262.TemporalStringOption.returns
#print axioms JsProof.Test262.TemporalStringOption.verified
#print axioms JsProof.Test262.TemporalStringOption.realized
#print axioms JsProof.Test262.TemporalStringOption.pass
#print axioms JsProof.Objects.Temporal.Exact.boundary
#print axioms JsProof.Objects.Temporal.Exact.split
#print axioms JsProof.Objects.Temporal.Exact.farther
#print axioms JsProof.Objects.Temporal.Exact.Boundary.earlier
#print axioms JsProof.Objects.Temporal.Exact.Boundary.beyond
#print axioms JsProof.Objects.Temporal.Exact.balanced
#print axioms JsProof.Objects.Temporal.Exact.finished
#print axioms JsProof.Objects.Temporal.Exact.exact_calendar
#print axioms JsProof.Objects.Temporal.Exact.derive
#print axioms JsProof.Objects.Temporal.Exact.Derivation.valid
#print axioms JsProof.Objects.Temporal.Exact.computed
#print axioms JsProof.Test262.TemporalStringOption.differs
#print axioms JsProof.Test262.TemporalStringOption.Difference.valid
#print axioms JsProof.Objects.Temporal.Render.same
#print axioms JsProof.Objects.Temporal.Render.checkedISO
#print axioms JsProof.Objects.Temporal.Render.inverse
#print axioms JsProof.Objects.Temporal.Render.widths
#print axioms JsProof.Objects.Temporal.Render.rounded
#print axioms JsProof.Objects.Temporal.Render.described
#print axioms JsProof.Objects.Temporal.Render.displayed
#print axioms JsProof.Objects.Temporal.Render.checked
#print axioms JsProof.Test262.TemporalStringOption.emit
#print axioms JsProof.Test262.TemporalStringOption.payload
#print axioms JsProof.Test262.TemporalStringOption.periodResult
#print axioms JsProof.Test262.TemporalStringOption.totalResult
#print axioms JsProof.Objects.Temporal.Add.record
#print axioms JsProof.Objects.Temporal.Add.Record.month
#print axioms JsProof.Objects.Temporal.Add.Record.clamp
#print axioms JsProof.Objects.Temporal.Add.Record.rest
#print axioms JsProof.Objects.Temporal.Add.inverse
#print axioms JsProof.Objects.Temporal.Add.computed
#print axioms JsProof.Objects.Temporal.Add.Added.valid
#print axioms JsProof.Objects.Temporal.Add.Added.family
#print axioms JsProof.Objects.Temporal.Add.Added.zoned
#print axioms JsProof.Test262.TemporalStringOption.observed
#print axioms JsProof.Test262.TemporalStringOption.added
#print axioms JsProof.Test262.TemporalStringOption.Addition.argument
#print axioms JsProof.Test262.TemporalStringOption.Addition.valid
#print axioms JsProof.Test262.TemporalStringOption.changed
#print axioms JsProof.Test262.TemporalStringOption.Changed.valid
#print axioms JsProof.Test262.TemporalStringOption.Changed.admits
#print axioms JsProof.Test262.TemporalStringOption.Computes.admits
#print axioms JsProof.Test262.TemporalStringOption.Clear.preserved
#print axioms JsProof.Test262.TemporalStringOption.provide
#print axioms JsProof.Test262.TemporalStringOption.Control.tie
#print axioms JsProof.Test262.TemporalStringOption.Control.before_epoch
#print axioms JsProof.Test262.TemporalStringOption.Control.wrong_rounding
#print axioms JsProof.Test262.TemporalStringOption.Control.zero_wrong_type
#print axioms JsProof.Test262.TemporalStringOption.Control.constructor_fails
#print axioms JsProof.Test262.TemporalStringOption.Control.invalid_reply
#print axioms JsProof.Test262.TemporalStringOption.Control.trunc
#print axioms JsProof.Test262.TemporalStringOption.Control.missing_unit
#print axioms JsProof.Test262.TemporalStringOption.Control.mismatch
#print axioms JsProof.Test262.TemporalStringOption.Control.duplicate
#print axioms JsProof.Test262.TemporalStringOption.Control.newline
#print axioms JsProof.Test262.TemporalStringOption.Control.trailing
#print axioms JsProof.Test262.TemporalStringOption.Control.forward
#print axioms JsProof.Test262.TemporalStringOption.Control.reversed
#print axioms JsProof.Test262.TemporalStringOption.Control.wrong_sign
#print axioms JsProof.Test262.TemporalStringOption.Control.same_binding
#print axioms JsProof.Test262.TemporalStringOption.Control.leap
#print axioms JsProof.Test262.TemporalStringOption.Control.before_constrain
#print axioms JsProof.Test262.TemporalStringOption.Control.end_of_month
#print axioms JsProof.Test262.TemporalStringOption.Control.elapsed
#print axioms JsProof.Test262.TemporalStringOption.Control.midnight
#print axioms JsProof.Test262.TemporalStringOption.Control.other_zone
#print axioms JsProof.Test262.TemporalStringOption.Control.year_month
#print axioms JsProof.Test262.TemporalStringOption.Control.finest
#print axioms JsProof.Test262.TemporalStringOption.Control.illegal
#print axioms JsProof.Test262.TemporalStringOption.Control.trim
#print axioms JsProof.Test262.TemporalStringOption.Control.padding
#print axioms JsProof.Test262.TemporalStringOption.Control.no_padding
#print axioms JsProof.Test262.TemporalStringOption.Control.utc_display
#print axioms JsProof.Test262.TemporalStringOption.Control.other_calendar
#print axioms JsProof.Test262.TemporalStringOption.Control.displayed_month
#print axioms JsProof.Test262.TemporalStringOption.Control.unbalanced
#print axioms JsProof.Test262.TemporalStringOption.Control.one_day_back
#print axioms JsProof.Test262.TemporalStringOption.Control.extra_minute
#print axioms JsProof.Test262.TemporalStringOption.Control.relative_missing
#print axioms JsProof.Test262.TemporalStringOption.Control.full_minutes
#print axioms JsProof.Test262.TemporalStringOption.Control.just_minutes
#print axioms JsProof.Test262.TemporalStringOption.Control.leap_then_one
#print axioms JsProof.Test262.TemporalStringOption.Control.leap_then_wrong
#print axioms JsProof.Test262.TemporalStringOption.Control.backwards
#print axioms JsProof.Test262.TemporalStringOption.Control.week_and_day
#print axioms JsProof.Test262.TemporalStringOption.Control.day_truncated
#print axioms JsProof.Test262.TemporalStringOption.Control.rejected_month
#print axioms JsProof.Test262.TemporalStringOption.Control.year_month_only
#print axioms JsProof.Test262.TemporalStringOption.Control.year_month_days
#print axioms JsProof.Test262.TemporalStringOption.Control.explicit_calls
#print axioms JsProof.Test262.TemporalStringOption.Control.explicit_fault
#print axioms JsProof.Test262.TemporalStringOption.Control.explicit_order
#print axioms JsProof.Test262.TemporalStringOption.Control.explicit_direction
#print axioms JsProof.Test262.TemporalStringOption.Control.reapply_constrain
#print axioms JsProof.Test262.TemporalStringOption.Control.partial_invalid
#print axioms JsProof.Test262.TemporalStringOption.Control.preserve_hour
#print axioms JsProof.Test262.TemporalStringOption.Control.patch_utc
#print axioms JsProof.Test262.TemporalStringOption.Control.interpret_zone
#print axioms JsProof.Test262.TemporalStringOption.Control.reject_zone
