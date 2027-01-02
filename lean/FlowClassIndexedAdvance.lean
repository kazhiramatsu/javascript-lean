import FlowClassIndexedCursor

/-! Advance through the measured data property and produce the result object.
    This successful data-only path has the same endpoint under both cursor
    conventions because there is no observable hook between their reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexedLoop
open Objects (ObjectId Key Heap)
open Objects.Iteration
open Objects.Iteration.Indexed (Layout World Kind)
open Objects.IteratorResult (doneKey valueKey)
open Linear (effect sequence machine Code Cell emit)
variable {S : Type}

def resume (p : Layout) : Code (World S) ObjectId :=
  .read fun w =>
    match w.cursor.source with
    | none => emit (Indexed.finish p)
    | some i =>
      (measure i).bind fun n =>
        if w.cursor.index < n then
          (pick p i w.cursor.index w.cursor.kind).bind fun v =>
            (emit fun u => Indexed.emit p u v false).bind fun j =>
              .read fun t => .write (Indexed.advance t w.cursor.index) (.done j)
        else .write (Indexed.stopped w) (emit (Indexed.finish p))

theorem resume_effect (p) (w : World S) : effect (resume p) w = Indexed.resume25 p w := by
  rw [resume,effect,Indexed.resume25]
  cases w.cursor.source with
  | none => rfl
  | some i =>
    dsimp only
    rw [sequence,measure_effect]
    cases Indexed.size w.heap i with
    | none => rfl
    | some n =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      by_cases before : w.cursor.index < n
      · rw [ite_eq_left before,ite_eq_left before,sequence,pick_effect]
        cases Indexed.select (Indexed.plain p) i w.cursor.index w w.cursor.kind <;> rfl
      rw [ite_eq_right before,ite_eq_right before]
      rfl

theorem resume_iff {p} {w t : World S} {i} :
    Runs machine (resume p) w i t ↔ Indexed.Step (Indexed.plain p) w (i,t) := by
  rw [Linear.runs_iff,resume_effect,Indexed.pure_step]

theorem next_eq (p) (w : World S) :
    effect (resume p) w = Indexed.next (Indexed.plain p) w :=
  (resume_effect p w).trans (Indexed.pure_editions p w)

end JsProof.Flow.IndexedLoop
