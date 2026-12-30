import Test262TemporalBagEvents
import Test262TemporalStringPrecision

/-!
Read options using the shared display order. A missing value never
enters a primitive accessor. The explicit UTC identifier is used directly,
and calendar and offset controls here select the default presentation.
Keep validation steps in the plan without recording a second Get.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results)
open TemporalStringPrecision (Bound bound site)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open StringPrecision (Setting Printed)

def fields : List Step → List Field
  | [] => []
  | .get k::xs => k::fields xs
  | .validate ..::xs => fields xs

def preference : Field → Hint
  | .timeZone => .raw
  | .roundingIncrement => .number
  | _ => .text

def reads (xs : List Step) : Steps :=
  (fields xs).map fun k => (ascii k.name,preference k)

def entry (b : Bag) (plan : List Step) (k : Field) : Scalar :=
  if (fields plan).any (fun j => decide (j = k)) then b.fetch (ascii k.name) else .missing

def text (b : Bag) (plan : List Step) (k : Field) : Option Text :=
  match entry b plan k with
  | .text s => some s
  | _ => none

def validStep (b : Bag) (plan : List Step) (s : Step) : Bool :=
  match entry b plan s.field with
  | .missing => true
  | .text value =>
    match s.field with
    | .timeZone => decide (value = ascii "UTC")
    | .timeZoneName | .offset | .calendarName => decide (value = ascii "auto")
    | _ => decide (s.check .display (text b plan) = .next)
  | _ => false

def configuration (b : Bag) (plan : List Step) : Option Setting := do
  guard (plan.all (validStep b plan))
  let get := text b plan
  let p ← Render.requested (get .smallestUnit)
  let m ← match get .roundingMode with
    | none => some Mode.trunc
    | some x => Rounding.readMode x
  return ⟨p,m,.implicitISO⟩

def withZone (b : Bag) (plan : List Step) := (text b plan .timeZone).isSome

structure Plan (f : Family) (b : Bag) (xs : List Step) (log : Events) (cfg : Setting) : Prop where
  order : Options.readOrder .display f = some xs
  accessed : Reads b (reads xs) (results b (reads xs)) log
  accepted : xs.all (validStep b xs) = true
  settings : configuration b xs = some cfg

theorem plan {f b xs log cfg}
    (order : Options.readOrder .display f = some xs)
    (traced : verify b (reads xs) = true)
    (same : TemporalBagEvents.checkLog (events b (reads xs)) log = true)
    (ok : configuration b xs = some cfg) : Plan f b xs log cfg := by
  rw [← TemporalBagEvents.log_eq same]
  refine ⟨order,TemporalBagEvents.verifiedReads traced,?_,ok⟩
  unfold configuration at ok
  cases valid : xs.all (validStep b xs)
  · rw [valid] at ok
    cases ok
  · rfl

end JsProof.Test262.TemporalDisplayEvents
