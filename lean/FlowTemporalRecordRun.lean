import FlowTemporalRecordBody
import FlowTemporalWalkValues

/-!
A single example has no iteration or input array. A loop creates a
literal and checks every length and element read, including termination.
The incoming print support is enough for both directions of the exact
post-state equivalence. The original heap extension follows from the
actions and is never checked as a final admission predicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalInvalidComposition (setup setup_iff setup_preserves)
variable {inputs : Inputs}

def repeatInputs (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalRecord.Program)
    (i fn : ObjectId) : Inputs → Code S Unit
  | .once x => body strict r e p i fn x
  | .loop ids => TemporalWalk.over r (item strict r e p i fn) (ids.map TemporalRecord.text)

theorem repeat_iff (printer : Printable w r fn) :
    Runs sys (repeatInputs strict r e p i fn inputs) w () z ↔
      Iterations strict r e p i fn w inputs z := by
  cases inputs with
  | once x =>
    rw [repeatInputs,body_iff printer]
    exact ⟨Iterations.once,fun h => by cases h with | once run => exact run⟩
  | loop ids =>
    rw [repeatInputs,TemporalWalk.over_iff (rel := Item strict r e p i fn)
      (fun ext => item_iff (printer.later ext)) item_frame]
    constructor
    · rintro ⟨_,_,arr,steps⟩
      rw [List.length_map] at steps
      exact .loop arr steps
    · intro h
      cases h with
      | loop arr steps => exact ⟨_,_,arr,by rw [List.length_map]; exact steps⟩

theorem repeat_frame (h : Iterations strict r e p i fn w inputs z) : w.extendsHeap z := by
  cases h with
  | once run => exact body_frame run
  | loop arr steps =>
    exact World.append (TemporalWalk.literal_frame arr)
      (TemporalWalk.walk_frame item_frame steps)

def compile (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalRecord.Program)
    (fn : ObjectId) : Code S Unit :=
  (setup r p.binding).bind fun i => repeatInputs strict r e p i fn p.inputs

theorem run_iff (printer : Printable w r fn) :
    Runs sys (compile strict r e p fn) w () z ↔ Executed strict r e p fn w z := by
  rw [compile,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,began,next⟩
    have init := setup_iff.mp began
    have ext := setup_preserves init
    have ran := (repeat_iff (printer.later ext)).mp next
    exact ⟨_,_,init,ran,World.append ext (repeat_frame ran)⟩
  · rintro ⟨_,_,init,ran,_⟩
    exact ⟨_,_,setup_iff.mpr init,
      (repeat_iff (printer.later (setup_preserves init))).mpr ran⟩

theorem execution_iff (printer : Printable w r fn) :
    TemporalWorld.Trace (compile strict r e p fn) w () z ↔ Executed strict r e p fn w z :=
  TemporalWorld.trace_iff.trans (run_iff printer)

theorem then_iff {A : Type} {after : Code S A} {result : A} (printer : Printable w r fn) :
    TemporalWorld.Trace (seq (compile strict r e p fn) after) w result t ↔
    ∃ u, Executed strict r e p fn w u ∧ TemporalWorld.Trace after u result t := by
  rw [TemporalWorld.trace_iff,seq_iff]
  exact exists_congr fun _ => and_congr (run_iff printer) TemporalWorld.trace_iff.symm

end JsProof.Test262.TemporalRecordComposition
