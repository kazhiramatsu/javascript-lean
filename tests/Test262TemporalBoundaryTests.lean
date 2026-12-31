import Test262TemporalBoundaryFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary.Control
open Objects.Temporal Objects.Temporal.Civil

def fromMarch : Start :=
  ⟨{year:=some 2022,monthCode:=some ⟨3,false⟩,day:=some 1},true⟩
def data : Program :=
  ⟨⟨.fixed .gregory,.date⟩,false,[("quarter",{months:=3})],[("origin",fromMarch)]⟩

theorem forward : ready data = true := by kernel_rfl

theorem reverseUTC : ready {data with
    params:=⟨.fixed .gregory,.zoned⟩,sub:=true,
    dates:=[("utc",{fromMarch with reject:=false})]} = true := by kernel_rfl

theorem noDurations : ready {data with durations:=[]} = false := by kernel_rfl
theorem noDates : ready {data with dates:=[]} = false := by kernel_rfl
theorem invalidMonth : ready {data with dates:=[("missing",
    ⟨{year:=some 2022,monthCode:=some ⟨13,false⟩,day:=some 1},false⟩)]} = false := by kernel_rfl
theorem oversized : ready {data with durations:=[("big",{months:=4294967296})]} = false := by
  kernel_rfl
theorem duplicate : ready {data with dates:=[("quarter",fromMarch)]} = false := by kernel_rfl
theorem shadow : ready {data with dates:=[("duration",fromMarch)]} = false := by kernel_rfl
theorem collision : ready {data with durations:=[("dates",{months:=2})]} = false := by kernel_rfl

def parsed (f : Tokens → Option Tokens) (s : String) :=
  match (Fragments.read s).bind f with
  | some [] => true
  | _ => false

def backward := Parser.months true true "startReverse" "endReverse"

theorem negated : parsed backward
    "const startReverse=endReverse.subtract(duration.negated());" := by kernel_rfl
theorem sameDirection : parsed backward
    "const startReverse=endReverse.subtract(duration);" = false := by kernel_rfl

def loop := Parser.untilFirst false "x" "y"
theorem advancing : parsed loop
    "var y=x.add({days:1});while(y.day!==1){y=y.add({days:1});}" := by kernel_rfl
theorem stale : parsed loop
    "var y=x.add({days:1});while(y.day!==1){y=x.add({days:1});}" = false := by kernel_rfl
theorem retreat : parsed loop
    "var y=x.add({days:1});while(y.day!==1){y=y.add({days:-1});}" = false := by kernel_rfl

theorem swapped : parsed (Parser.entries [("first",0),("last",1)]) "last,first];" = false := by
  kernel_rfl
theorem swappedOperands : parsed (Parser.bounded "x" "y" false)
    "assert.sameValue(y.day,Math.min(x.day,x.daysInMonth));" = false := by kernel_rfl
theorem unfinished : (Fragments.read "const x = 1; /* swallowed").isNone := by kernel_rfl
theorem incomplete : (Fragments.read "`not finished").isNone := by kernel_rfl

def isoData : Program :=
  ⟨⟨.iso,.date⟩,false,[("forward",{months:=2}),("back",{months:=-2})],
    [("autumn",⟨{year:=some 1999,monthCode:=some ⟨12,false⟩,day:=some 1},true⟩)]⟩

example : ready isoData := by kernel_rfl
example : ready {isoData with params:=⟨.iso,.dateTime⟩,sub:=true} := by kernel_rfl
example : ready {isoData with params:=⟨.iso,.zoned⟩} := by kernel_rfl

theorem iso_calendar_input (fields : Fields) (kind : CalendarYear.Kind) :
    source ⟨.iso,kind⟩ fields .calendar = none := rfl

theorem iso_era (v : DateValue) (kind : CalendarYear.Kind) :
    (v.read .iso kind).era = none := rfl

theorem iso_plan (year : Int) :
    Civil.System.iso.plan year = (Civil.System.fixed .gregory).plan year := rfl

theorem iso_scope (kind : CalendarYear.Kind) :
    calendarBinding ⟨.iso,kind⟩ = [] := rfl

def dateRead (system : Civil.System) (k : CalendarYear.Kind) (s : String) :=
  match lexAll s with
  | .ok ts => match Parser.date system k ts with
    | some (_,[]) => true
    | _ => false
  | _ => false

def midnight := "const a=Temporal.PlainDate.from({year:2033,monthCode:'M02',day:1"
example : dateRead .iso .date (midnight ++ "},options);") = true := by kernel_rfl
example : dateRead .iso .date (midnight ++ ",calendar},options);") = false := by kernel_rfl
example : dateRead (.fixed .gregory) .date (midnight ++ "},options);") = false := by kernel_rfl

def zoneInput (z : String) :=
  "const event=Temporal.ZonedDateTime.from({year:2001,monthCode:'M09',day:1," ++
    "hour:12,minute:34,timeZone:'" ++ z ++ "'},options);"

example : dateRead .iso .zoned (zoneInput "UTC") = true := by kernel_rfl
example : dateRead .iso .zoned (zoneInput "+01:00") = false := by kernel_rfl

end JsProof.Test262.TemporalBoundary.Control

#print axioms JsProof.Test262.TemporalBoundary.Control.iso_calendar_input
#print axioms JsProof.Test262.TemporalBoundary.Control.iso_era
#print axioms JsProof.Test262.TemporalBoundary.Control.iso_plan
#print axioms JsProof.Test262.TemporalBoundary.Control.iso_scope

#print axioms JsProof.Test262.TemporalBoundary.each
#print axioms JsProof.Test262.TemporalBoundary.entryMem
#print axioms JsProof.Test262.TemporalBoundary.signed
#print axioms JsProof.Test262.TemporalBoundary.called
#print axioms JsProof.Test262.TemporalBoundary.walk
#print axioms JsProof.Test262.TemporalBoundary.Walk.ends
#print axioms JsProof.Test262.TemporalBoundary.minimum
#print axioms JsProof.Test262.TemporalBoundary.observed
#print axioms JsProof.Test262.TemporalBoundary.travel
#print axioms JsProof.Test262.TemporalBoundary.complete
#print axioms JsProof.Test262.TemporalBoundary.verifiedPair
#print axioms JsProof.Test262.TemporalBoundary.Live.keep
#print axioms JsProof.Test262.TemporalBoundary.Live.resolved
#print axioms JsProof.Test262.TemporalBoundary.Example.live
#print axioms JsProof.Test262.TemporalBoundary.newSpan
#print axioms JsProof.Test262.TemporalBoundary.Span.keep
#print axioms JsProof.Test262.TemporalBoundary.reversed
#print axioms JsProof.Test262.TemporalBoundary.bag
#print axioms JsProof.Test262.TemporalBoundary.Source.keep
#print axioms JsProof.Test262.TemporalBoundary.supplied
#print axioms JsProof.Test262.TemporalBoundary.invoke
#print axioms JsProof.Test262.TemporalBoundary.readDay
#print axioms JsProof.Test262.TemporalBoundary.assertMinimum
#print axioms JsProof.Test262.TemporalBoundary.compared
#print axioms JsProof.Test262.TemporalBoundary.member
#print axioms JsProof.Test262.TemporalBoundary.progress
#print axioms JsProof.Test262.TemporalBoundary.journey
#print axioms JsProof.Test262.TemporalBoundary.initAll
#print axioms JsProof.Test262.TemporalBoundary.block
#print axioms JsProof.Test262.TemporalBoundary.body
#print axioms JsProof.Test262.TemporalBoundary.cycle
#print axioms JsProof.Test262.TemporalBoundary.Dense.exampleMethods
#print axioms JsProof.Test262.TemporalBoundary.Dense.Methods.keep
#print axioms JsProof.Test262.TemporalBoundary.Dense.Table.keep
#print axioms JsProof.Test262.TemporalBoundary.Dense.build
#print axioms JsProof.Test262.TemporalBoundary.Dense.opened
#print axioms JsProof.Test262.TemporalBoundary.Dense.Table.limit
#print axioms JsProof.Test262.TemporalBoundary.Dense.measured
#print axioms JsProof.Test262.TemporalBoundary.Dense.position
#print axioms JsProof.Test262.TemporalBoundary.Dense.pull
#print axioms JsProof.Test262.TemporalBoundary.Dense.stop
#print axioms JsProof.Test262.TemporalBoundary.turns
#print axioms JsProof.Test262.TemporalBoundary.forOf
#print axioms JsProof.Test262.TemporalBoundary.constructed
#print axioms JsProof.Test262.TemporalBoundary.selected
#print axioms JsProof.Test262.TemporalBoundary.factory
#print axioms JsProof.Test262.TemporalBoundary.Available.keep
#print axioms JsProof.Test262.TemporalBoundary.durationStable
#print axioms JsProof.Test262.TemporalBoundary.dateStable
#print axioms JsProof.Test262.TemporalBoundary.Held.keep
#print axioms JsProof.Test262.TemporalBoundary.declarations
#print axioms JsProof.Test262.TemporalBoundary.literal
#print axioms JsProof.Test262.TemporalBoundary.declareOther
#print axioms JsProof.Test262.TemporalBoundary.initOther
#print axioms JsProof.Test262.TemporalBoundary.noShadow
#print axioms JsProof.Test262.TemporalBoundary.scope
#print axioms JsProof.Test262.TemporalBoundary.namesOf
#print axioms JsProof.Test262.TemporalBoundary.checked
#print axioms JsProof.Test262.TemporalBoundary.Tables.keep
#print axioms JsProof.Test262.TemporalBoundary.Tables.pair
#print axioms JsProof.Test262.TemporalBoundary.runDateClosed
#print axioms JsProof.Test262.TemporalBoundary.runDurationClosed
#print axioms JsProof.Test262.TemporalBoundary.executed
#print axioms JsProof.Test262.TemporalBoundary.transfer
#print axioms JsProof.Test262.TemporalBoundary.reads
#print axioms JsProof.Test262.TemporalBoundary.both
#print axioms JsProof.Test262.TemporalBoundary.everyRead
#print axioms JsProof.Test262.TemporalBoundary.input
#print axioms JsProof.Test262.TemporalBoundary.execution
#print axioms JsProof.Test262.TemporalBoundary.method
#print axioms JsProof.Test262.TemporalBoundary.verified
#print axioms JsProof.Test262.TemporalBoundary.pass
#print axioms JsProof.Test262.TemporalBoundary.Fragments.nil
#print axioms JsProof.Test262.TemporalBoundary.Fragments.cons
#print axioms JsProof.Test262.TemporalBoundary.Fragments.complete
#print axioms JsProof.Test262.TemporalBoundary.Fragments.pass
#print axioms JsProof.Test262.TemporalBoundary.Control.forward
#print axioms JsProof.Test262.TemporalBoundary.Control.reverseUTC
#print axioms JsProof.Test262.TemporalBoundary.Control.noDurations
#print axioms JsProof.Test262.TemporalBoundary.Control.noDates
#print axioms JsProof.Test262.TemporalBoundary.Control.invalidMonth
#print axioms JsProof.Test262.TemporalBoundary.Control.oversized
#print axioms JsProof.Test262.TemporalBoundary.Control.duplicate
#print axioms JsProof.Test262.TemporalBoundary.Control.shadow
#print axioms JsProof.Test262.TemporalBoundary.Control.collision
#print axioms JsProof.Test262.TemporalBoundary.Control.negated
#print axioms JsProof.Test262.TemporalBoundary.Control.sameDirection
#print axioms JsProof.Test262.TemporalBoundary.Control.advancing
#print axioms JsProof.Test262.TemporalBoundary.Control.stale
#print axioms JsProof.Test262.TemporalBoundary.Control.retreat
#print axioms JsProof.Test262.TemporalBoundary.Control.swapped
#print axioms JsProof.Test262.TemporalBoundary.Control.swappedOperands
#print axioms JsProof.Test262.TemporalBoundary.Control.unfinished
#print axioms JsProof.Test262.TemporalBoundary.Control.incomplete
