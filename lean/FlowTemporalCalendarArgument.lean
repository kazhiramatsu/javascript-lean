import Test262TemporalCalendar
import FlowTemporalInvalidMember
import FlowTemporalFieldsBag

/-!
The callback may use a direct value or destructure an indexed tuple.
A calendar field is retrieved from the supplied object by a real Get
with prototype lookup. The object must have no Temporal payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

open TemporalWorld (allocate allocate_iff slot checked_iff checkAt checkAt_iff)
open TemporalInvalidComposition (read_step)
open Assign (lengthKey indexKey)
variable {label : Option Text} {fields : Option Fields}

def unpack (v : V) : Option Text → V → Code S Unit
  | none,x => ensure (decide (x = v))
  | some s,.object i =>
    seq (slot i lengthKey (num 2))
      (seq (slot i (indexKey 0) v) (slot i (indexKey 1) (text s)))
  | some _,_ => .blocked "expected an indexed calendar tuple"

theorem unpack_iff : Runs sys (unpack v label x) w () t ↔ Open w v label x ∧ w = t := by
  constructor
  · intro ran
    cases label with
    | none =>
      obtain ⟨same,eq⟩ := ensure_iff.mp ran
      cases of_decide_eq_true same
      exact ⟨.direct,eq⟩
    | some =>
      cases x with
      | object =>
        obtain ⟨size,tail⟩ := read_step.mp ran
        obtain ⟨one,tail⟩ := read_step.mp tail
        obtain ⟨two,eq⟩ := checked_iff.mp tail
        exact ⟨.paired size one two,eq⟩
      | _ => cases ran
  · rintro ⟨h,rfl⟩
    cases h with
    | direct => exact ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩
    | paired size one two => exact read_step.mpr ⟨size,read_step.mpr ⟨one,TemporalWorld.slot_ok two⟩⟩

def arg (r : TemporalInvalid.Realm) (x : V) : Option Fields → Code S V
  | none => .done x
  | some props => (allocate (record r props x)).bind fun i => .done (.object i)

theorem arg_iff : Runs sys (arg r x fields) w v t ↔ Given r w x fields v t := by
  constructor
  · intro ran
    cases fields with
    | none => cases ran; exact .direct
    | some =>
      obtain ⟨_,_,alloc,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp alloc
      cases done; exact .bag
  · intro h
    cases h with
    | direct => exact .done
    | bag => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done

theorem arg_preserves (ok : Given r w x fields v t) : w.extendsHeap t := by
  cases ok with
  | direct => exact World.unchanged _
  | bag => exact World.push_preserves _ _ _

def locate (x : V) : Bool → V → Code S Unit
  | false,v => ensure (decide (v = x))
  | true,.object j =>
    seq (TemporalFields.unbranded j) (checkAt 2 j (key "calendar") x)
  | true,_ => .blocked "expected an object with a calendar field"

theorem locate_iff : Runs sys (locate x field v) w () t ↔ Locate w x field v ∧ w = t := by
  constructor
  · intro ran
    cases field with
    | false =>
      obtain ⟨eq,rfl⟩ := ensure_iff.mp ran
      cases of_decide_eq_true eq
      exact ⟨.direct,rfl⟩
    | true =>
      cases v with
      | object =>
        obtain ⟨_,first,read⟩ := seq_iff.mp ran
        obtain ⟨empty,rfl⟩ := TemporalFields.unbranded_iff.mp first
        obtain ⟨get,rfl⟩ := checkAt_iff.mp read
        exact ⟨.bag empty get,rfl⟩
      | _ => cases ran
  · rintro ⟨ok,rfl⟩
    cases ok with
    | direct => exact ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩
    | bag empty read =>
      exact seq_iff.mpr
        ⟨_,TemporalFields.unbranded_iff.mpr ⟨empty,rfl⟩,checkAt_iff.mpr ⟨read,rfl⟩⟩

end JsProof.Test262.TemporalCalendarComposition
