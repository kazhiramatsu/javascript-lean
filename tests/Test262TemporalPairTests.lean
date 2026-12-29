import Test262TemporalPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 42000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalPair.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta
open TemporalMove (Context)

def dates : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def january : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 1,day:=some 31},false⟩
def march : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 3,day:=some 30},false⟩
def first : Sample := ⟨{months:=1,days:=30},ascii "by year"⟩
def second : Sample := ⟨first.amount,ascii "by month"⟩
def item : Row := ⟨key "left",key "right",first,second⟩
def pack (qs : List Row) : Program :=
  ⟨[.calendar,.date (key "left") january,.date (key "right") march],qs⟩

theorem accepted : verify dates (pack [item]) := by kernel_rfl
theorem table : verify dates (pack [item,item]) := by kernel_rfl
theorem backwards : verify {dates with sub:=true} (pack [item]) = false := by kernel_rfl
theorem empty : verify dates (pack []) = false := by kernel_rfl
theorem badSecond : verify dates
    (pack [{item with months:=⟨{months:=2},ascii "too far"⟩}]) = false := by kernel_rfl
theorem badFirst : verify dates (pack [{item with years:=⟨{},[]⟩}]) = false := by kernel_rfl
theorem unbound : verify dates (pack [{item with second:=key "other"}]) = false := by kernel_rfl
theorem fakeDate : verify dates (pack [{item with first:=key "calendar"}]) = false := by kernel_rfl
theorem extra : (assemble [.start,.row item true,.finish,.finish]).isSome = false := by kernel_rfl
theorem badComma : (assemble [.start,.row item false,.row item false,.finish]).isSome = false := by kernel_rfl
theorem hole : (read dates "[left, right,, [0,1,0,30,'a'], [0,1,0,30,'b']]").isSome = false := by kernel_rfl
theorem shortRow : (read dates "[left, right, [1,0,'a'], [0,12,'b']]").isSome = false := by kernel_rfl
theorem goodRow : (read dates "[left, right, [0,1,0,30,'a'], [0,1,0,30,'b'],],").isSome := by kernel_rfl
theorem shortMonth : (read ⟨⟨.fixed .gregory,.yearMonth⟩,true⟩
    "[a,b,[-1,0,'aa'],[0,-12,'bb']]").isSome := by kernel_rfl
theorem extraTime : (read dates "[a,b,[1,0,0,0,1,'a'],[0,12,0,0,'b']]").isSome = false := by kernel_rfl
theorem marker : (Parser.scan 32 false (bytes "#weeks")).isSome = false := by kernel_rfl
theorem suffix : (Parser.scan 600 false (bytes (Parser.template "weeks"))).isSome := by kernel_rfl
theorem changedLabel : (Parser.scan 600 false (bytes (Parser.template "hours"))).isSome = false := by kernel_rfl
theorem otherZone : (Parser.withISO "one" ((Parser.scan 160 false
    (bytes "const oneISO=one.withCalendar('japanese');")).getD [])).isSome = false := by kernel_rfl
theorem day : Difference.uniform .dateTime false (-59) = {days:= -59} := by kernel_rfl
theorem hour : Difference.uniform .zoned false (-59) = {hours:= -1416} := by kernel_rfl
theorem week : Difference.uniform .zoned true (-59) = {weeks:= -8,days:= -3} := by kernel_rfl
theorem mixedClocks : Difference.fromPayload .zoned false false
    (.zonedUTC 1) (.zonedUTC nsPerDay) = none := by kernel_rfl
theorem unbranded : Difference.fromPayload .date false false
    (.zonedUTC 0) (.zonedUTC nsPerDay) = none := by kernel_rfl

end JsProof.Test262.TemporalPair.Control

#print axioms JsProof.Test262.TemporalPair.Control.accepted
#print axioms JsProof.Test262.TemporalPair.Control.table
#print axioms JsProof.Test262.TemporalPair.Control.backwards
#print axioms JsProof.Test262.TemporalPair.Control.empty
#print axioms JsProof.Test262.TemporalPair.Control.badSecond
#print axioms JsProof.Test262.TemporalPair.Control.badFirst
#print axioms JsProof.Test262.TemporalPair.Control.unbound
#print axioms JsProof.Test262.TemporalPair.Control.fakeDate
#print axioms JsProof.Test262.TemporalPair.Control.extra
#print axioms JsProof.Test262.TemporalPair.Control.badComma
#print axioms JsProof.Test262.TemporalPair.Control.hole
#print axioms JsProof.Test262.TemporalPair.Control.shortRow
#print axioms JsProof.Test262.TemporalPair.Control.goodRow
#print axioms JsProof.Test262.TemporalPair.Control.shortMonth
#print axioms JsProof.Test262.TemporalPair.Control.extraTime
#print axioms JsProof.Test262.TemporalPair.Control.marker
#print axioms JsProof.Test262.TemporalPair.Control.suffix
#print axioms JsProof.Test262.TemporalPair.Control.changedLabel
#print axioms JsProof.Test262.TemporalPair.Control.otherZone
#print axioms JsProof.Test262.TemporalPair.Control.day
#print axioms JsProof.Test262.TemporalPair.Control.hour
#print axioms JsProof.Test262.TemporalPair.Control.week
#print axioms JsProof.Test262.TemporalPair.Control.mixedClocks
#print axioms JsProof.Test262.TemporalPair.Control.unbranded
#print axioms JsProof.Test262.TemporalPair.Locals.openAll
#print axioms JsProof.Test262.TemporalPair.Locals.interleave
#print axioms JsProof.Test262.TemporalPair.Locals.bind
#print axioms JsProof.Test262.TemporalPair.Locals.unreadable
#print axioms JsProof.Test262.TemporalPair.Locals.first
#print axioms JsProof.Test262.TemporalPair.Locals.change
#print axioms JsProof.Test262.TemporalPair.Locals.second
#print axioms JsProof.Test262.TemporalPair.Checks
#print axioms JsProof.Test262.TemporalPair.checks
#print axioms JsProof.Test262.TemporalPair.called
#print axioms JsProof.Test262.TemporalPair.available
#print axioms JsProof.Test262.TemporalPair.Growth.extension
#print axioms JsProof.Test262.TemporalPair.withISO
#print axioms JsProof.Test262.TemporalPair.identifier
#print axioms JsProof.Test262.TemporalPair.requested
#print axioms JsProof.Test262.TemporalPair.unchanged
#print axioms JsProof.Test262.TemporalPair.returned
#print axioms JsProof.Test262.TemporalPair.labelled
#print axioms JsProof.Test262.TemporalPair.labels
#print axioms JsProof.Test262.TemporalPair.prepared
#print axioms JsProof.Test262.TemporalPair.twice
#print axioms JsProof.Test262.TemporalPair.closed
#print axioms JsProof.Test262.TemporalPair.realized
#print axioms JsProof.Test262.TemporalPair.verified
#print axioms JsProof.Test262.TemporalPair.Staged.pass
#print axioms JsProof.Objects.Temporal.Civil.Difference.wholeWeek
#print axioms JsProof.Objects.Temporal.Civil.Difference.byHours
#print axioms JsProof.Objects.Temporal.Civil.Difference.physical
