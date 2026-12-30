import Test262TemporalLocaleFormat
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalLocaleFormat.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "var duration = new Temporal.Duration();assert.sameValue(typeof duration.toLocaleString(),\"string\");" = true := by kernel_rfl
example : accepts "const date = new Temporal.PlainDateTime(2024,4,19,7);assert.sameValue(typeof date.toLocaleString(\"en\",{timeStyle:\"short\"}),\"string\");assert.sameValue(typeof date.toLocaleString(\"en\",{dateStyle:\"short\"}),\"string\");" = true := by kernel_rfl
example : accepts "const date = new Temporal.PlainYearMonth(2024,2);assert.sameValue(typeof date.toLocaleString(undefined,{calendar:\"iso8601\"}),\"string\");" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.Instant(314159n);const defaultFormatter=new Intl.DateTimeFormat([],Object.create(null));const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString();assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(undefined);assert.sameValue(actualImplicit,expected,\"same text\");" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(99n,\"UTC\");const defaultFormatter=new Intl.DateTimeFormat(\"en\",{year:\"numeric\",month:\"numeric\",day:\"numeric\",hour:\"numeric\",minute:\"numeric\",second:\"numeric\",timeZoneName:\"short\",timeZone:\"UTC\",});const expected=defaultFormatter.format(datetime.toInstant());const actualExplicit=datetime.toLocaleString(\"en\",undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(\"en\");assert.sameValue(actualImplicit,expected,\"same text\");" = true := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat([],Object.create(null));const {calendar}=defaultFormatter.resolvedOptions();const datetime=new Temporal.PlainMonthDay(2,26,calendar);const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString();assert.sameValue(actualImplicit,expected,\"same text\");" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainTime(17,25,23);const defaultFormatter=new Intl.DateTimeFormat(\"en\");const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",{timeStyle:undefined});assert.sameValue(actualExplicit,expected,\"same text\");" = true := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat(\"en\");const {calendar}=defaultFormatter.resolvedOptions();const datetime=new Temporal.PlainYearMonth(2025,4,calendar);const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",{dateStyle:undefined});assert.sameValue(actualExplicit,expected,\"same text\");" = true := by kernel_rfl
example : accepts "var duration = new Temporal.Duration();assert.sameValue(typeof duration.toLocaleString(),\"number\");" = false := by kernel_rfl
example : accepts "const date = new Temporal.PlainDate(2024,4,19,7);assert.sameValue(typeof date.toLocaleString(\"en\",{timeStyle:\"short\"}),\"string\");assert.sameValue(typeof date.toLocaleString(\"en\",{dateStyle:\"short\"}),\"string\");" = false := by kernel_rfl
example : accepts "const date = new Temporal.PlainTime(8);assert.sameValue(typeof date.toLocaleString(\"en\",{timeStyle:\"short\"}),\"string\");assert.sameValue(typeof date.toLocaleString(\"en\",{dateStyle:\"short\"}),\"string\");" = false := by kernel_rfl
example : accepts "const date = new Temporal.PlainYearMonth(2024,2);assert.sameValue(typeof date.toLocaleString(undefined,{calendar:\"gregory\"}),\"string\");" = false := by kernel_rfl
example : accepts "const date = new Temporal.PlainYearMonth(2024,2);assert.sameValue(typeof date.toLocaleString(\"en\"),\"string\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.Instant(314159n);const defaultFormatter=new Intl.DateTimeFormat(\"en\",Object.create(null));const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString();assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(undefined);assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.Instant(314159n);const defaultFormatter=new Intl.DateTimeFormat([],Object.create(null));const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString();assert.sameValue(expected,expected,\"same text\");const actualImplicit=datetime.toLocaleString(undefined);assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(99n,\"UTC\");const defaultFormatter=new Intl.DateTimeFormat(\"en\",{year:\"numeric\",month:\"numeric\",day:\"numeric\",hour:\"numeric\",minute:\"numeric\",second:\"numeric\",timeZoneName:\"short\",timeZone:\"UTC\",});const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(\"en\");assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(99n,\"UTC\");const defaultFormatter=new Intl.DateTimeFormat(\"en\",{year:\"numeric\",month:\"numeric\",day:\"numeric\",hour:\"numeric\",minute:\"numeric\",second:\"numeric\",timeZone:\"UTC\",});const expected=defaultFormatter.format(datetime.toInstant());const actualExplicit=datetime.toLocaleString(\"en\",undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(\"en\");assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(99n,\"UTC\");const defaultFormatter=new Intl.DateTimeFormat(\"en\",{year:\"numeric\",month:\"numeric\",day:\"numeric\",hour:\"numeric\",minute:\"numeric\",second:\"numeric\",timeZoneName:\"short\",timeZone:\"CET\",});const expected=defaultFormatter.format(datetime.toInstant());const actualExplicit=datetime.toLocaleString(\"en\",undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(\"en\");assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(99,\"UTC\");const defaultFormatter=new Intl.DateTimeFormat(\"en\",{year:\"numeric\",month:\"numeric\",day:\"numeric\",hour:\"numeric\",minute:\"numeric\",second:\"numeric\",timeZoneName:\"short\",timeZone:\"UTC\",});const expected=defaultFormatter.format(datetime.toInstant());const actualExplicit=datetime.toLocaleString(\"en\",undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString(\"en\");assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat([],Object.create(null));const {calendar}=defaultFormatter.resolvedOptions();const datetime=new Temporal.PlainMonthDay(2,26,\"iso8601\");const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString();assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat([],Object.create(null));const {calendar}=defaultFormatter.resolvedOptions();const datetime=new Temporal.PlainMonthDay(2,31,calendar);const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(undefined);assert.sameValue(actualExplicit,expected,\"same text\");const actualImplicit=datetime.toLocaleString();assert.sameValue(actualImplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainTime(17,25,23);const defaultFormatter=new Intl.DateTimeFormat(\"en\");const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",{timeStyle:\"short\"});assert.sameValue(actualExplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat(\"en\");const {calendar}=defaultFormatter.resolvedOptions();const datetime=new Temporal.PlainYearMonth(2025,4,calendar);const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",{timeStyle:\"short\"});assert.sameValue(actualExplicit,expected,\"same text\");" = false := by kernel_rfl
example : accepts "const defaultFormatter=new Intl.DateTimeFormat(\"en\");const {calendar}=defaultFormatter.resolved();const datetime=new Temporal.PlainYearMonth(2025,4,calendar);const expected=defaultFormatter.format(datetime);const actualExplicit=datetime.toLocaleString(\"en\",{dateStyle:undefined});assert.sameValue(actualExplicit,expected,\"same text\");" = false := by kernel_rfl

end JsProof.Test262.TemporalLocaleFormat.Examples

#print axioms JsProof.Objects.Temporal.LocaleFormat.default_zone
#print axioms JsProof.Objects.Temporal.LocaleFormat.incompatible
#print axioms JsProof.Objects.Temporal.LocaleFormat.fields_when_plain
#print axioms JsProof.Objects.Temporal.LocaleFormat.selected
#print axioms JsProof.Objects.Temporal.LocaleFormat.matches_selected
#print axioms JsProof.Objects.Temporal.LocaleFormat.compatible_of_accepts
#print axioms JsProof.Objects.Temporal.LocaleFormat.instant
#print axioms JsProof.Test262.TemporalLocaleFormat.request
#print axioms JsProof.Test262.TemporalLocaleFormat.agreement
#print axioms JsProof.Test262.TemporalLocaleFormat.parent
#print axioms JsProof.Test262.TemporalLocaleFormat.own
#print axioms JsProof.Test262.TemporalLocaleFormat.lookup
#print axioms JsProof.Test262.TemporalLocaleFormat.Live.keep
#print axioms JsProof.Test262.TemporalLocaleFormat.live
#print axioms JsProof.Test262.TemporalLocaleFormat.reads
#print axioms JsProof.Test262.TemporalLocaleFormat.bind
#print axioms JsProof.Test262.TemporalLocaleFormat.locale
#print axioms JsProof.Test262.TemporalLocaleFormat.prepare
#print axioms JsProof.Test262.TemporalLocaleFormat.reference
#print axioms JsProof.Test262.TemporalLocaleFormat.returned
#print axioms JsProof.Test262.TemporalLocaleFormat.call
#print axioms JsProof.Test262.TemporalLocaleFormat.run
#print axioms JsProof.Test262.TemporalLocaleFormat.calendar_binding
#print axioms JsProof.Test262.TemporalLocaleFormat.verified
#print axioms JsProof.Test262.TemporalLocaleFormat.realized

#print axioms JsProof.Test262.TemporalLocaleFormat.prove
