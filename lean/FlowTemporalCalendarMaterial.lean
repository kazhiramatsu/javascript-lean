import Test262TemporalCalendar
import FlowTemporalTypesSamples

/-!
Create input values in source order. A symbol advances the symbol
supply, an empty object and a Duration have distinct internal slots,
and only labelled values require a second allocation for a tuple.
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

open TemporalWorld (allocate allocate_iff)
open TemporalInvalidComposition (construct construct_iff construction_preserves)
variable {sample : Sample} {label : Option Text}

def material (r : TemporalInvalid.Realm) : Sample → Code S V
  | .scalar d => .done (.primitive d)
  | .symbol => TemporalTypesComposition.fresh
  | .empty => (allocate {prototype := some r.objectProto}).bind fun i => .done (.object i)
  | .duration => (construct r zero).bind fun i => .done (.object i)

theorem material_iff : Runs sys (material r sample) w x t ↔ Make r w sample x t := by
  constructor
  · intro ran
    cases sample with
    | scalar => cases ran; exact .scalar
    | symbol =>
      rw [material,TemporalTypesComposition.fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact .symbol
    | empty =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done; exact .empty
    | duration =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      cases done; exact .duration (construct_iff.mp made)
  · intro h
    cases h with
    | scalar => exact .done
    | symbol => exact .read (.write .done)
    | empty => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done
    | duration h => exact Runs.bind (construct_iff.mpr h) .done

theorem material_preserves (made : Make r w sample x t) : w.extendsHeap t := by
  cases made with
  | scalar | symbol => exact World.unchanged _
  | empty => exact World.push_preserves _ _ _
  | duration h => exact construction_preserves h

def tuple (r : TemporalInvalid.Realm) (v : V) : Option Text → Code S V
  | none => .done v
  | some s => (allocate (pair r v s)).bind fun i => .done (.object i)

theorem tuple_iff : Runs sys (tuple r v label) w x t ↔ Wrap r w v label x t := by
  constructor
  · intro ran
    cases label with
    | none => cases ran; exact .direct
    | some =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .paired rfl
  · intro h
    cases h with
    | direct => exact .done
    | paired => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done

theorem tuple_preserves (ok : Wrap r w v label x t) : w.extendsHeap t := by
  cases ok with
  | direct => exact World.unchanged _
  | paired => exact World.push_preserves _ _ _

end JsProof.Test262.TemporalCalendarComposition
