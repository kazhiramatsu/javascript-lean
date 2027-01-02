import FlowClassIndexedCycle

/-! Bridge the iterator walk to the reference relation and split any prefix
    before the sole final done request. Do not restart the cursor at a cut. -/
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

def Models (body : Body S) (act : ArrayBody.Action S) : Prop :=
  ∀ {v h t}, Runs machine (body v) h () t ↔ act v h = some t

variable {p : Layout} {body : Body S} {act : ArrayBody.Action S}
  {xs ys : List Objects.Value} {w t : World S}

theorem walk_iff (ok : Models body act) :
    Runs machine (walk p body xs) w () t ↔ ArrayBody.Walk p act xs w t := by
  induction xs generalizing w with
  | nil =>
    rw [nil]
    exact ⟨fun ⟨_,next,last⟩ => .done next last,
      fun done => by cases done with | done next last => exact ⟨_,next,last⟩⟩
  | cons x xs ih =>
    rw [cons]
    constructor
    · rintro ⟨_,_,_,next,active,ran,tail⟩
      exact .next next active (ok.mp ran) (ih.mp tail)
    intro seen
    cases seen with
    | next next active ran tail => exact ⟨_,_,_,next,active,ok.mpr ran,ih.mpr tail⟩

def Trace (p : Layout) (body : Body S) (xs : List Objects.Value) (w t : World S) :=
  VM.Trace Linear.expansion (VM.start (walk p body xs) w) (VM.start (.done ()) t)

theorem trace_iff (ok : Models body act) :
    Trace p body xs w t ↔ ArrayBody.drain p act xs w = some t :=
  VM.execution_iff.trans ((walk_iff ok).trans ArrayBody.drain_iff.symm)

theorem append : Trace p body (xs ++ ys) w t ↔
    ∃ u, VM.Trace Linear.expansion (VM.start (Series.compile (iteration p body) xs) w)
      (VM.start (.done ()) u) ∧ Trace p body ys u t := by
  rw [Trace,VM.execution_iff,walk,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,done⟩
    obtain ⟨_,first,last⟩ := Series.append.mp ran
    exact ⟨_,VM.execution_iff.mpr first,VM.execution_iff.mpr (.bind last done)⟩
  rintro ⟨_,entry,rest⟩
  obtain ⟨_,_,tail,done⟩ := Runs.bind_iff.mp (VM.execution_iff.mp rest)
  exact ⟨_,_,Series.append.mpr ⟨_,VM.execution_iff.mp entry,tail⟩,done⟩

theorem exhausted (ran : Trace p body xs w t) : t.cursor.source = none := by
  obtain ⟨_,_,_,last⟩ := Runs.bind_iff.mp (VM.execution_iff.mp ran)
  obtain ⟨_,_,_,closed⟩ := finish_iff.mp last
  exact closed

end JsProof.Flow.IndexedLoop
