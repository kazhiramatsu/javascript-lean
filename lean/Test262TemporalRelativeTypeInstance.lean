import ObjectTemporalRelativeTypeUnits
import Test262TemporalRelativeCalendar

/-!
Keep the actual Duration slots from construction across both input arrays. This evidence determines whether an undefined anchor can be omitted.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Call)
open TemporalRelativeCalendar (Scope Other)
open TemporalWrong (Make Sample Row)
open GeneratorMeta (V key ascii)
open RelativeType (requiresDate nonzero calendar largest)
open TemporalRound (Point Held)
open Options (Measure)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V} {d : Duration}

def point (d : Duration) : Point := ⟨.duration d,0⟩

def duration (x : Input) : Option Duration := do
  let ⟨.duration d,0⟩ ← TemporalRound.prepare x | none
  return d

theorem prepared {arg} (ok : duration arg = some d) :
    TemporalRound.prepare arg = some (point d) := by
  unfold duration at ok
  obtain ⟨pt,hit,tail⟩ := GeneratorMeta.unpack ok
  split at tail
  · cases tail
    exact hit
  · cases tail

structure Context (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action)
    (d : Duration) (i : ObjectId) (w : World S) : Prop where
  scope : Scope r e fn a w
  held : Held r w (point d) i
  valid : d.valid = true

theorem Context.keep (h : Context r e fn a d i w) (ext : w.extendsHeap z) :
    Context r e fn a d i z :=
  ⟨h.scope.keep ext,h.held.more ext,h.valid⟩

theorem Context.receiver (h : Context r e fn a d i w) : Operands r w i i :=
  ⟨⟨_,h.held,rfl,h.valid⟩,⟨_,h.held,rfl,h.valid⟩⟩

theorem construct {arg} (strict : Bool) (h : Scope r e fn a w) (ok : duration arg = some d) :
    ∃ i t, TemporalRelativeReject.Constructed strict r w arg i t ∧ Context r e fn a d i t ∧
      w.extendsHeap t := by
  have converted := TemporalRound.converted (prepared ok)
  have root : TemporalBuiltin.ValueSlot w.heap r.root "Duration" r.ctor := by
    have path := h.initial.home.live.first
    cases hm : a.method <;> rw [hm] at path <;> exact path
  obtain ⟨i,t,made,held,wt⟩ := TemporalRound.create r w converted.valid
  exact ⟨i,t,⟨TemporalBuiltin.resolved strict (.ctor root),h.initial.home.callable,_,converted,
    rfl,made,held⟩,⟨h.keep wt,held,converted.valid⟩,wt⟩

end JsProof.Test262.TemporalRelativeType
