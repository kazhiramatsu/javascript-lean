import FlowTemporalRecordCopies
import FlowSeries

/-!
A sequence may depend on facts about the entry heap, e.g. that the
ordinary object printer is present. Every successful step must preserve
that heap fragment. The hypotheses apply to individual steps only.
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

open TemporalInfinity (Series)
variable {A : Type} {one : A → Code S Unit} {rel : TemporalInfinity.Step S A}
  {tasks more : List A} {pos : Nat} {base : World S}

theorem series_frame (frame : ∀ {x w t}, rel x w t → w.extendsHeap t)
    (ran : Series rel (fun _ _ _ => True) w pos tasks t) : w.extendsHeap t := by
  induction ran with
  | done => exact World.unchanged _
  | next _ call _ rest => exact World.append (frame call) rest

theorem series_at (frame : ∀ {x w t}, rel x w t → w.extendsHeap t)
    (each : ∀ {x w t}, base.extendsHeap w → (Runs sys (one x) w () t ↔ rel x w t))
    (initial : base.extendsHeap w) :
    Runs sys (Flow.Series.compile one tasks) w () t ↔
      Series rel (fun _ _ _ => True) w pos tasks t := by
  induction tasks generalizing w pos with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .done),fun h => by cases h; rfl⟩
  | cons x tasks ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,call,rest⟩
      have step := (each initial).mp call
      exact .next trivial step ((ih (World.append initial (frame step))).mp rest)
    · intro h
      cases h with
      | next _ step rest =>
        exact ⟨_,(each initial).mpr step,(ih (World.append initial (frame step))).mpr rest⟩

theorem series_iff (frame : ∀ {x w t}, rel x w t → w.extendsHeap t)
    (each : ∀ {x u t}, w.extendsHeap u → (Runs sys (one x) u () t ↔ rel x u t)) :
    Runs sys (Flow.Series.compile one tasks) w () t ↔ Sequence rel tasks w t :=
  series_at frame each (World.unchanged _)

theorem append : TemporalWorld.Trace (Flow.Series.compile one (tasks ++ more)) w () t ↔
    ∃ u, TemporalWorld.Trace (Flow.Series.compile one tasks) w () u ∧
      TemporalWorld.Trace (Flow.Series.compile one more) u () t :=
  Flow.Series.trace_append

end JsProof.Test262.TemporalRecordComposition
