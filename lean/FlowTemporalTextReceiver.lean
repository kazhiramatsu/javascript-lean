import FlowTemporalTextEntry

/-!
For member calls, evaluate the bound object before preparing the argument.
The property bag variant may allocate. An invocation from a local constructor
keeps its fresh allocation, while the two static forms have no receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (invoke invoke_iff invoke_preserves)

def enter (r : TemporalInvalid.Realm) (i : ObjectId) (e : TemporalText.Example) :
    Action → Code S (Option ISO.Reading)
  | .fromString _ | .selfCompare _ => .done none
  | .both f => shared r f i
  | .member f op => (shared r f i).bind fun base =>
      seq (invoke r ⟨f,op⟩ i e.arg (memberCall op)) (.done base)
  | .localEquals n => localZone r e n

variable {act : Action}

theorem enter_iff : Runs sys (enter r i e act) w b t ↔ Entered r w e i act b t := by
  cases act with
  | fromString =>
    exact ⟨(fun run => by cases run; exact .fromString),fun x => by cases x; exact .done⟩
  | selfCompare =>
    exact ⟨(fun run => by cases run; exact .selfCompare),fun x => by cases x; exact .done⟩
  | both =>
    rw [enter,shared_iff]
    constructor
    · rintro ⟨hit,rfl⟩; exact .both hit
    · intro x; cases x with | both h => exact ⟨h,rfl⟩
  | member =>
    rw [enter,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,bound,next⟩
      obtain ⟨found,rfl⟩ := shared_iff.mp bound
      obtain ⟨_,inv,done⟩ := seq_iff.mp next
      cases done
      exact .member found (invoke_iff.mp inv)
    · intro x
      cases x with
      | member h inv => exact ⟨_,_,shared_iff.mpr ⟨h,rfl⟩,seq_iff.mpr ⟨_,invoke_iff.mpr inv,.done⟩⟩
  | localEquals => exact local_iff

theorem enter_preserves (entry : Entered r w e i act b t) : w.extendsHeap t := by
  cases entry with
  | fromString | selfCompare | both => exact World.unchanged _
  | member _ inv => exact invoke_preserves inv
  | localEquals _ _ _ made _ => exact made.2.2.2.2.2.2

theorem receiver_unique {other : Option ISO.Reading} (x : Entered r w e i act b t)
    (y : Entered r w e i act other u) : b = other ∧ t = u :=
  TemporalWorld.deterministic (sys := TemporalWorld.system) (enter_iff.mpr x) (enter_iff.mpr y)

end JsProof.Test262.TemporalTextComposition
