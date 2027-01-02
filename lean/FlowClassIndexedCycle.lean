import FlowClassIndexedResult
import FlowSeries

/-! Compile an arbitrary body at each value. The cursor remains private
    while the callback receives and may replace the current heap. -/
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

abbrev Body (S : Type) := Objects.Value → Code (Heap S) Unit

def iteration (p : Layout) (body : Body S) (v : Objects.Value) : Code (World S) Unit :=
  (take p v).bind fun _ => storage.embed (body v)

theorem one {p} {body : Body S} {v w u} :
    Runs machine (iteration p body v) w () u ↔
    ∃ i t h, Indexed.Step (Indexed.plain p) w (i,t) ∧ ArrayBody.active t i v ∧
      Runs machine (body v) t.heap () h ∧ u = {t with heap := h} := by
  rw [iteration,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,ran⟩
    obtain ⟨i,next,active⟩ := take_iff.mp seen
    obtain ⟨h,effect,rfl⟩ := storage.frame.mp ran
    exact ⟨_,_,_,next,active,effect,rfl⟩
  rintro ⟨_,_,_,next,active,effect,rfl⟩
  exact ⟨_,_,take_iff.mpr ⟨_,next,active⟩,storage.frame.mpr ⟨_,effect,rfl⟩⟩

def walk (p : Layout) (body : Body S) (xs : List Objects.Value) :=
  (Series.compile (iteration p body) xs).bind fun _ => finish p

theorem nil {p} {body : Body S} {w t} : Runs machine (walk p body []) w () t ↔
    ∃ j, Indexed.Step (Indexed.plain p) w (j,t) ∧ ArrayBody.finished t j :=
  finish_iff

theorem cons {p} {body : Body S} {x xs w z} :
    Runs machine (walk p body (x :: xs)) w () z ↔
    ∃ i t h, Indexed.Step (Indexed.plain p) w (i,t) ∧ ArrayBody.active t i x ∧
      Runs machine (body x) t.heap () h ∧ Runs machine (walk p body xs) {t with heap := h} () z := by
  rw [walk,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,compiled,done⟩
    obtain ⟨_,first,rest⟩ := Series.cons.mp compiled
    obtain ⟨i,t,h,next,active,doneBody,rfl⟩ := one.mp first
    exact ⟨i,t,h,next,active,doneBody,.bind rest done⟩
  rintro ⟨_,_,_,next,active,doneBody,tail⟩
  obtain ⟨_,_,rest,done⟩ := Runs.bind_iff.mp tail
  exact ⟨_,_,Series.cons.mpr ⟨_,one.mpr ⟨_,_,_,next,active,doneBody,rfl⟩,rest⟩,done⟩

end JsProof.Flow.IndexedLoop
