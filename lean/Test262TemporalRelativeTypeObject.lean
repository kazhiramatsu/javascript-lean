import Test262TemporalRelativeTypeUndefined

/-!
Unbranded constructors have no fields to read. Both prototype inputs reach the day accessor immediately after calendar. The actual accessor and receiver trigger a failed internal-slot check, before trying any other field.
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

open TemporalWrong (AccessorFailure Reads)
def ordered := Part.calendar :: TemporalRelativeShape.keys

inductive TypeFailure (w : World S) : V → Fault → Prop where
  | primitive {value} : TemporalCalendar.kind value = true →
      TypeFailure w (.primitive value) .type
  | symbol {n} : TypeFailure w (.symbol n) .type
  | blank {id} : w.internal id = none → Reads w id ordered →
      TemporalRelativeShape.Missing [] .year → TypeFailure w (.object id) .type
  | brand {id target getter} : TemporalWrong.leading target = [.calendar] →
      TemporalWrong.first target = .day → AccessorFailure w target id getter →
      TypeFailure w (.object id) .type

theorem typeFailure (h : Other w x) : TypeFailure w x .type := by
  cases h with
  | primitive ok => exact .primitive ok
  | symbol => exact .symbol
  | bare b => exact .blank b.slot (TemporalWrong.reads _ (fun k _ => b.absent k)) (.year rfl)
  | getter ok proto =>
    rcases ok with rfl | rfl <;> exact .brand rfl rfl (TemporalWrong.throws proto)

def Wrong (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action)
    (i : ObjectId) (x : V) (w z : World S) :=
  ∃ y label, TemporalCalendar.Open w y (some label) x ∧
    Call strict r e fn a i i TypeFailure .type y w z

theorem wrong {items} (strict : Bool) (h : Context r e fn a d i w) (ok : Needs a d)
    (valid : TemporalRelativeCalendar.nonempty items = true) :
    ∃ z, TemporalRelativeCalendar.ForEach r items (Wrong strict r e fn a i) w z ∧
      w.extendsHeap z := by
  apply TemporalRelativeCalendar.each h.scope valid
  intro x u wu opened
  obtain ⟨y,label,values,other⟩ := opened
  have here := h.keep wu
  obtain ⟨z,caught,uz⟩ := TemporalRelativeShape.call (why := TypeFailure) (x := y)
    strict here.scope.initial here.receiver ok.options .type
    (fun _ ext => typeFailure (other.later ext))
  exact ⟨z,⟨_,_,values,caught⟩,uz⟩

end JsProof.Test262.TemporalRelativeType
