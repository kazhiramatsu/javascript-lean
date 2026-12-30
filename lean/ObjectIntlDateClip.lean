import ObjectIntlDateInput

/-!
ECMA-402 PartitionDateTimePattern and PartitionDateTimeRangePattern on numeric arguments. The Temporal integration makes this branch HandleDateTimeOthers. The normalized millisecond inputs determine all subsequent calls, even with reversed endpoints. No locale string is fixed here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateClip
open Values (Number)
open Dates (Epoch)

abbrev Window := Int × Option Int
def clipped : Epoch → Option Epoch → Option Window
  | .finite x,none => some (x,none)
  | .finite x,some (.finite y) => some (x,some y)
  | _,_ => none

def inputs (x : Number) (y : Option Number) :=
  clipped (Dates.TimeClip.run x) (y.map Dates.TimeClip.run)

variable {S : Type}
def result (proto : ObjectId) (h : Heap S) : Option Window → Outcome S Window
  | none => DateInput.exception proto h
  | some w => (.normal w,h)

def value (n : Number) := Value.primitive (.number n)
def atMeasure : Endpoints.Measure → Epoch
  | .instant n => Dates.TimeClip.run n
  | _ => .invalid

def single (slots : Slots) (owner : ObjectId) (ops : Strings.Ops S) (proto : ObjectId)
    (h : Heap S) (x : Value) :=
  DateInput.run slots (.object owner) ops proto .nan x h fun m t =>
    some (result proto t (clipped (atMeasure m) none))

def method (parts : Bool) := if parts then Endpoints.Method.dateParts else .date

def pair (slots : Slots) (owner : ObjectId) (ops : Strings.Ops S) (proto : ObjectId)
    (h : Heap S) (x y : Value) (parts : Bool) :=
  Outcome.after (Endpoints.run (method parts) slots ops proto h (.object owner) [x,y])
    fun m t => some (result proto t (clipped (atMeasure m.left) (some (atMeasure m.right))))

def run (slots : Slots) (owner : ObjectId) (ops : Strings.Ops S) (proto : ObjectId)
    (h : Heap S) (x : Number) (y : Option Number) (parts : Bool) :=
  match y with
  | none => single slots owner ops proto h (value x)
  | some b => pair slots owner ops proto h (value x) (value b) parts

theorem execute {slots : Slots} {owner : ObjectId}
    (valid : slots owner Service.dateTime.name = true) (ops : Strings.Ops S)
    (proto : ObjectId) (h : Heap S) (x : Number) (y : Option Number) (parts : Bool) :
    run slots owner ops proto h x y parts = some (result proto h (inputs x y)) := by
  cases y with
  | none =>
    rw [run,single,DateInput.ready valid]
    change DateInput.finish proto (fun m t => some (result proto t (clipped (atMeasure m) none))) (.instant x) h = _
    rw [DateInput.finish,Endpoints.Measure.bad,inputs,atMeasure]
    cases Dates.TimeClip.run x <;> rfl
  | some n =>
    have branded : slots owner (method parts).service.name = true := by cases parts <;> exact valid
    rw [run,pair,Endpoints.run,Intl.accepts branded]
    have measured : Endpoints.normalize (method parts) ops proto h (value x) (value n) =
        some (Endpoints.finish proto (.instant x) (.instant n) h) := by cases parts <;> rfl
    rw [show Endpoints.pair [value x,value n] = (value x,value n) from rfl]
    dsimp only
    rw [measured,Endpoints.finish,Endpoints.Measure.bad,Endpoints.Measure.bad,inputs]
    rw [Option.map_some]
    cases hx : Dates.TimeClip.run x <;> cases hn : Dates.TimeClip.run n <;> try rfl
    change some (result proto h (clipped (Dates.TimeClip.run x) (some (Dates.TimeClip.run n)))) = _
    rw [hx,hn]

end JsProof.Objects.Intl.DateClip
