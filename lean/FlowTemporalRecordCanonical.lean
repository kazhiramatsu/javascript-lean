import FlowTemporalRecordRun

/-!
A structural fold computes a unique final world from the program and
its entry world. The existence proof uses setup and iteration progress
from the record rules. Neither the fold nor the compiled plan requires
a supplied return value, a post-state candidate or a checked premise.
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

open TemporalInvalidComposition (setup_iff)

def canonical (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalRecord.Program)
    (fn : ObjectId) (w : World S) : Option (World S) :=
  (TemporalPlans.evaluate (compile strict r e p fn) w).map Prod.snd

theorem canonical_trace :
    canonical strict r e p fn w = some z ↔ TemporalWorld.Trace (compile strict r e p fn) w () z := by
  rw [canonical,TemporalWorld.trace_iff,TemporalPlans.evaluates_iff]
  cases TemporalPlans.evaluate (compile strict r e p fn) w with
  | none => exact ⟨(fun h => by cases h), fun h => by cases h⟩
  | some pair =>
    obtain ⟨⟨⟩,_⟩ := pair
    exact ⟨fun h => (by cases h; rfl),fun h => by cases h; rfl⟩

theorem canonical_result (printer : Printable w r fn) :
    canonical strict r e p fn w = some z ↔ Executed strict r e p fn w z :=
  canonical_trace.trans (execution_iff printer)

theorem unique_result (printer : Printable w r fn)
    (first : Executed strict r e p fn w t) (second : Executed strict r e p fn w z) : t = z :=
  Option.some.inj (((canonical_result printer).mpr first).symm.trans
    ((canonical_result printer).mpr second))

theorem total (strict : Bool) (live : Global r e p.site w) (clean : Clean r w)
    (printer : Printable w r fn) (h : Checked helpers p val) :
    ∃ z, canonical strict r e p fn w = some z ∧ w.extendsHeap z := by
  obtain ⟨i,u,began,bound,ext⟩ := TemporalText.bound r w h.setup
  obtain ⟨z,steps,more⟩ := iterate strict (live.preserved ext) bound (clean.preserved ext)
    (printer.later ext) h
  refine ⟨z,canonical_trace.mpr (TemporalWorld.trace_iff.mpr ?_),World.append ext more⟩
  rw [compile]
  exact Runs.bind (setup_iff.mpr began) ((repeat_iff (printer.later ext)).mpr steps)

end JsProof.Test262.TemporalRecordComposition
