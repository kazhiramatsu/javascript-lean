import Test262TemporalFieldEventsNumber

/-!
Prepare complete ISO field sets, including year, month and monthCode
where applicable. Since every numeric component is supplied, an update
keeps no old numeric component. Partial updates are outside this fragment.
The calendar and time zone gates still distinguish update and factory.
The numeric month must agree with the supplied ISO code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)

def scalarHint : Part → Hint
  | .calendar | .timeZone => .raw
  | .monthCode | .offset => .text
  | _ => .number

def accesses (f : Family) (update : Bool) : Steps :=
  (TemporalTypes.order update f).map fun k => (ascii k.name,scalarHint k)

def equals (b : Bag) (k : Part) (s : Text) :=
  match part b k with
  | .text value => decide (s = value)
  | _ => false

def absent (b : Bag) (k : Part) :=
  match part b k with
  | .missing => true
  | _ => false

def iso (b : Bag) (f : Family) (update : Bool) :=
  if update then absent b .calendar && absent b .timeZone
  else f == .time || absent b .calendar || equals b .calendar (ascii "iso8601")

def zone (b : Bag) (f : Family) (update : Bool) :=
  f != .zonedDateTime ||
    ((update || equals b .timeZone (ascii "UTC")) && equals b .offset (ascii "+00:00"))

def componentKeys (f : Family) :=
  (TemporalTypes.fields false f).filter TemporalTypes.numberKey

def complete (f : Family) (b : Bag) (xs : TemporalTypes.Bag) :=
  match f with
  | .duration | .instant => false
  | .time => true
  | _ =>
    let month := TemporalDefault.numeric xs .month 0
    decide (1 ≤ month ∧ month ≤ 12) && equals b .monthCode (77::Render.digits 2 month)

def computed (f : Family) (update : Bool) (b : Bag) : Option Payload := do
  guard (iso b f update && zone b f update)
  let xs ← numeric b (componentKeys f)
  guard (complete f b xs)
  Constrain.finish f (TemporalDefault.patch xs TemporalDefault.initial)

structure Resolved (f : Family) (update : Bool) (b : Bag) (v : Payload) : Prop where
  calendar : iso b f update = true
  zoneOK : zone b f update = true
  fromFields : ∃ xs, Converted b (componentKeys f) xs ∧ complete f b xs = true ∧
    Constrain.Returned f (TemporalDefault.patch xs TemporalDefault.initial) v

variable {f : Family} {b : Bag} {update : Bool} {v : Payload} {log : Events}

theorem resolved (h : computed f update b = some v) : Resolved f update b v := by
  obtain ⟨_,ok,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨xs,values,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,all,finish⟩ := Assign.bind_some_iff.mp h
  obtain ⟨cal,tz⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded ok)
  exact ⟨cal,tz,xs,converted values,GeneratorMeta.guarded all,Constrain.returned_iff.mp finish⟩

theorem Resolved.valid (h : Resolved f update b v) : v.family = f ∧ v.valid = true := by
  obtain ⟨_,_,_,done⟩ := h.fromFields
  exact ⟨done.family,done.valid⟩

def traced (f : Family) (update : Bool) (b : Bag) (log : Events) :=
  let ks := accesses f update
  verify b ks && checkLog (events b ks) log

theorem accessed (ok : traced f update b log = true) :
    Reads b (accesses f update) (results b (accesses f update)) log := by
  obtain ⟨trace,h⟩ := Bool.and_eq_true_iff.mp ok
  rw [← log_eq h]
  exact TemporalBagEvents.verifiedReads trace

end JsProof.Test262.TemporalFieldEvents
