import Test262TemporalMoveStaged
import Test262ReplayFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.TemporalMove.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta

def c : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def jan : TemporalBoundary.Start := ⟨{year:=some 2024,monthCode:=some ⟨1,false⟩,day:=some 31},false⟩
def feb : TemporalMerge.Expected := ⟨⟨2024,2,"M02",some 29,none,some ⟨"ce",2024⟩⟩,false⟩
def plus (reject : Bool) : Call :=
  ⟨.named (key "today"),.inlineValue {months:=1},reject⟩
def beginning : List Statement := [.calendar,.date (key "today") jan]

def badFeb (reject : Bool) : TemporalBoundary.Start :=
  ⟨{year:=some 2024,month:=some 2,day:=some 31},reject⟩
def badStart (reject : Bool) : Call :=
  ⟨.inlineValue (badFeb reject),.inlineValue {months:=1},false⟩
def afterFeb (day : Nat) : TemporalMerge.Expected :=
  ⟨⟨2024,3,"M03",some day,none,some ⟨"ce",2024⟩⟩,false⟩

theorem receiverFirst : verify c [.calendar,.normal (badStart false) (afterFeb 29)] :=
    by kernel_rfl
theorem noUnboundedDay : verify c [.calendar,.normal (badStart false) (afterFeb 31)] =
    false := by kernel_rfl
theorem rejectReceiver : verify c [.calendar,.options,.normal (badStart true) (afterFeb 29)] =
    false := by kernel_rfl
theorem zeroDay : fromBag c.p ⟨{year:=some 2024,month:=some 2,day:=some 0},false⟩ =
    none := by kernel_rfl

theorem constrain : verify c (beginning ++ [.normal (plus false) feb]) := by kernel_rfl
theorem rejected : verify c (beginning ++ [.options,.rejected (plus true)]) := by kernel_rfl
theorem overflowRequired : verify c (beginning ++ [.rejected (plus false)]) = false := by kernel_rfl
theorem tdzOptions : verify c (beginning ++ [.rejected (plus true),.options]) = false := by kernel_rfl
theorem tdzCalendar : verify c [.date (key "today") jan,.calendar,.normal (plus false) feb] =
    false := by kernel_rfl
theorem duplicateCalendar : verify c (.calendar::beginning ++ [.normal (plus false) feb]) =
    false := by kernel_rfl
theorem noTest : verify c beginning = false := by kernel_rfl
theorem mixedSigns : verify c (beginning ++ [.duration (key "d") {years:=1,days:=-1},
    .normal (plus false) feb]) = false := by kernel_rfl
theorem wrongLeapDay : verify c (beginning ++ [.normal (plus false)
    {feb with view:={feb.view with day:=some 28}}]) = false := by kernel_rfl
theorem wrongEra : verify c (beginning ++ [.normal (plus false)
    {feb with view:={feb.view with era:=none}}]) = false := by kernel_rfl

def setupPair := beginning ++ [.duration (key "m") {months:=1},.duration (key "n") {months:=-1}]
def round (m : Mode) (day : Nat) : Statement :=
  .roundTrip m (key "today") (key "m") (key "n")
    ⟨⟨2024,1,"M01",some day,none,some ⟨"ce",2024⟩⟩,false⟩

theorem lostTwoDays : verify c (setupPair ++ [round .fixed 29]) := by kernel_rfl
theorem noCancellation : verify c (setupPair ++ [round .fixed 31]) = false := by kernel_rfl
theorem reassigned : verify c (setupPair ++ [round .declare 29,round .update 29]) := by kernel_rfl
theorem constAssignment : verify c (setupPair ++ [round .fixed 29,round .update 29]) =
    false := by kernel_rfl
theorem noGlobal : verify c (setupPair ++ [round .update 29]) = false := by kernel_rfl
theorem wrongOperator : read c
    "TemporalHelpers.assertPlainDate(x.subtract(y),2024,1,'M01',1,'subtract');" = none := by kernel_rfl
theorem wrongClock : read {c with p:={c.p with kind:=.dateTime}}
    "const x=Temporal.PlainDateTime.from({year:2024,month:1,day:1,hour:11,minute:34,calendar});" =
    none := by kernel_rfl
theorem suffix : read c "const a = new Temporal.Duration(8); extra();" = none := by kernel_rfl
theorem missingSemi : read c "const a = new Temporal.Duration(8)" = none := by kernel_rfl

def jan31 : TemporalMerge.Expected :=
  ⟨⟨2024,1,"M01",some 31,none,some ⟨"ce",2024⟩⟩,false⟩
def direct : Statement := .inspect (.named (key "today")) jan31
theorem readDirect : (read c
    "TemporalHelpers.assertPlainDate(today,2024,1,'M01',31,'same day','ce',2024);").isSome :=
  by kernel_rfl
theorem evaluateNamed : verify c (beginning ++ [direct]) := by kernel_rfl
theorem evaluateInline : verify c [.calendar,.inspect (.inlineValue jan) jan31] :=
  by kernel_rfl
theorem earlyRead : verify c (direct :: beginning) = false := by kernel_rfl
theorem wrongResult : verify c (beginning ++ [.inspect (.named (key "today")) feb]) =
    false := by kernel_rfl
theorem unboundPolicy : verify c [.calendar,.inspect (.inlineValue {jan with reject:=true}) jan31] =
    false := by kernel_rfl
theorem wrongObject : verify c [.calendar,.options,.inspect (.named policy) jan31] =
    false := by kernel_rfl

def ethiopic : Context := ⟨⟨.fixed .ethiopic,.date⟩,false⟩
def atAA (n y : Int) : Statement :=
  .inspect (.inlineValue ⟨{era:=some "aa",eraYear:=some n,month:=some 1,day:=some 1},true⟩)
    ⟨⟨y,1,"M01",some 1,none,some ⟨"aa",n⟩⟩,false⟩
theorem beforeEra : verify ethiopic [.calendar,.options,atAA 0 (-5500),atAA (-1) (-5501)] :=
  by kernel_rfl
theorem eraOffset : verify ethiopic [.calendar,.options,atAA 0 (-5499)] = false :=
  by kernel_rfl
theorem providerEdge : verify ethiopic [.calendar,.options,atAA (-4500) (-10000)] :=
  by kernel_rfl
theorem providerMissing : verify ethiopic [.calendar,.options,atAA (-4501) (-10001)] = false :=
  by kernel_rfl

def isoContext : Context := ⟨⟨.iso,.date⟩,false⟩

def bareMove (start test : String) :=
  match read isoContext start,read isoContext test with
  | some a,some b => verify isoContext [a,b]
  | _,_ => false

def daySource (more : String) :=
  "const newYear = Temporal.PlainDate.from({year:2020,monthCode:'M01',day:31" ++ more ++ "});"

def leapProbe (more : String) :=
  "TemporalHelpers.assertPlainDate(newYear.add(new Temporal.Duration(0,1)),2020,2,'M02',29,'clamp" ++
    "'" ++ more ++ ");"

theorem iso_clamp : bareMove (daySource "") (leapProbe "") = true := by kernel_rfl
example : bareMove (daySource ",calendar") (leapProbe "") = false := by kernel_rfl
example : bareMove (daySource "") (leapProbe ",'ce',2020") = false := by kernel_rfl
example : (read isoContext "const calendar='iso8601';").isNone = true := by kernel_rfl
example : (read isoContext "const x=Temporal.PlainDate.from({year:2020,monthCode:'M01',day:31,era:'ce'});").isNone = true := by kernel_rfl

def zone : Context := ⟨⟨.iso,.zoned⟩,true⟩
def zoneShift (id : String) :=
  "TemporalHelpers.assertPlainDateTime(Temporal.ZonedDateTime.from({year:2024,monthCode:'M01',day:2," ++
  "hour:12,minute:34,timeZone:'" ++ id ++ "'}).subtract(new Temporal.Duration(0,0,0,3)).toPlainDateTime()," ++
  "2023,12,'M12',30,12,34,0,0,0,0,'December');"

theorem iso_utc : ((read zone (zoneShift "UTC")).any fun x => verify zone [x]) = true := by kernel_rfl
example : (read zone (zoneShift "+01:00")).isNone = true := by kernel_rfl

example : (read (Context.mk ⟨.fixed .gregory,.date⟩ false) (daySource "")).isNone =
    true := by kernel_rfl

end JsProof.Test262.TemporalMove.Control

#print axioms JsProof.Test262.TemporalMove.Control.iso_clamp
#print axioms JsProof.Test262.TemporalMove.Control.iso_utc
#print axioms JsProof.Test262.TemporalMove.Control.readDirect
#print axioms JsProof.Test262.TemporalMove.Control.evaluateNamed
#print axioms JsProof.Test262.TemporalMove.Control.evaluateInline
#print axioms JsProof.Test262.TemporalMove.Control.earlyRead
#print axioms JsProof.Test262.TemporalMove.Control.wrongResult
#print axioms JsProof.Test262.TemporalMove.Control.unboundPolicy
#print axioms JsProof.Test262.TemporalMove.Control.wrongObject
#print axioms JsProof.Test262.TemporalMove.Control.beforeEra
#print axioms JsProof.Test262.TemporalMove.Control.eraOffset
#print axioms JsProof.Test262.TemporalMove.Control.providerEdge
#print axioms JsProof.Test262.TemporalMove.Control.providerMissing
#print axioms JsProof.Test262.ReplayFragments.spelling

#print axioms JsProof.Test262.TemporalMove.Represents.keep
#print axioms JsProof.Test262.TemporalMove.State.extend
#print axioms JsProof.Test262.TemporalMove.State.add
#print axioms JsProof.Test262.TemporalMove.State.priorDate
#print axioms JsProof.Test262.TemporalMove.State.priorDuration
#print axioms JsProof.Test262.TemporalMove.State.policy
#print axioms JsProof.Test262.TemporalMove.arguments
#print axioms JsProof.Test262.TemporalMove.regulated
#print axioms JsProof.Test262.TemporalMove.builtFromBag
#print axioms JsProof.Test262.TemporalMove.Control.receiverFirst
#print axioms JsProof.Test262.TemporalMove.Control.noUnboundedDay
#print axioms JsProof.Test262.TemporalMove.Control.rejectReceiver
#print axioms JsProof.Test262.TemporalMove.Control.zeroDay
#print axioms JsProof.Test262.TemporalMove.made
#print axioms JsProof.Test262.TemporalMove.receiver
#print axioms JsProof.Test262.TemporalMove.construct
#print axioms JsProof.Test262.TemporalMove.argument
#print axioms JsProof.Test262.TemporalMove.finish
#print axioms JsProof.Test262.TemporalMove.invoked
#print axioms JsProof.Test262.TemporalMove.Invoked.valid
#print axioms JsProof.Test262.TemporalMove.Invoked.rejected
#print axioms JsProof.Test262.TemporalMove.chained
#print axioms JsProof.Test262.TemporalMove.globalAfterInit
#print axioms JsProof.Test262.TemporalMove.State.locals
#print axioms JsProof.Test262.TemporalMove.setup
#print axioms JsProof.Test262.TemporalMove.bind
#print axioms JsProof.Test262.TemporalMove.assignGlobal
#print axioms JsProof.Test262.TemporalMove.assign
#print axioms JsProof.Test262.TemporalMove.calendarStep
#print axioms JsProof.Test262.TemporalMove.optionsStep
#print axioms JsProof.Test262.TemporalMove.durationStep
#print axioms JsProof.Test262.TemporalMove.dateStep
#print axioms JsProof.Test262.TemporalMove.progress
#print axioms JsProof.Test262.TemporalMove.execute
#print axioms JsProof.Test262.TemporalMove.realized
#print axioms JsProof.Test262.TemporalMove.verified
#print axioms JsProof.Test262.TemporalMove.Staged.join
#print axioms JsProof.Test262.TemporalMove.Staged.finish
#print axioms JsProof.Test262.TemporalMove.Staged.pass
#print axioms JsProof.Test262.TemporalMove.Control.constrain
#print axioms JsProof.Test262.TemporalMove.Control.rejected
#print axioms JsProof.Test262.TemporalMove.Control.overflowRequired
#print axioms JsProof.Test262.TemporalMove.Control.tdzOptions
#print axioms JsProof.Test262.TemporalMove.Control.tdzCalendar
#print axioms JsProof.Test262.TemporalMove.Control.duplicateCalendar
#print axioms JsProof.Test262.TemporalMove.Control.noTest
#print axioms JsProof.Test262.TemporalMove.Control.mixedSigns
#print axioms JsProof.Test262.TemporalMove.Control.wrongLeapDay
#print axioms JsProof.Test262.TemporalMove.Control.wrongEra
#print axioms JsProof.Test262.TemporalMove.Control.lostTwoDays
#print axioms JsProof.Test262.TemporalMove.Control.noCancellation
#print axioms JsProof.Test262.TemporalMove.Control.reassigned
#print axioms JsProof.Test262.TemporalMove.Control.constAssignment
#print axioms JsProof.Test262.TemporalMove.Control.noGlobal
#print axioms JsProof.Test262.TemporalMove.Control.wrongOperator
#print axioms JsProof.Test262.TemporalMove.Control.wrongClock
#print axioms JsProof.Test262.TemporalMove.Control.suffix
#print axioms JsProof.Test262.TemporalMove.Control.missingSemi
