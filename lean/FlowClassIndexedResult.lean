import FlowClassIndexedAdvance

/-! Read done first. On the terminal result only verify that the cursor is
    closed. No value read or body invocation is scheduled at termination. -/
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

def expect (i : ObjectId) (k : Key) (v : Objects.Value) : Code (World S) Unit :=
  storage.embed (IndexedRead.check i k v)

theorem expect_iff {w t : World S} {i k v} :
    Runs machine (expect i k v) w () t ↔ Indexed.read w.heap i k = some v ∧ w = t := by
  rw [expect,Cell.frame]
  constructor
  · rintro ⟨_,ok,rfl⟩
    obtain ⟨same,rfl⟩ := IndexedRead.check_iff.mp ok
    exact ⟨same,rfl⟩
  rintro ⟨same,rfl⟩
  exact ⟨_,IndexedRead.check_iff.mpr ⟨same,rfl⟩,rfl⟩

def finish (p : Layout) : Code (World S) Unit :=
  (resume p).bind fun i =>
    (expect i doneKey (.primitive (.flag true))).bind fun _ =>
      .read fun t => if t.cursor.source = none then .done () else .blocked "iterator still live"

theorem finish_iff {p} {w t : World S} : Runs machine (finish p) w () t ↔
    ∃ j, Indexed.Step (Indexed.plain p) w (j,t) ∧ ArrayBody.finished t j := by
  rw [finish,Runs.bind_iff]
  constructor
  · rintro ⟨j,_,called,rest⟩
    obtain ⟨_,_,done,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := expect_iff.mp done
    rw [Runs.read_iff] at last
    split at last
    next closed => cases last; exact ⟨j,resume_iff.mp called,seen,closed⟩
    next => cases last
  rintro ⟨j,next,seen,closed⟩
  refine ⟨j,t,resume_iff.mpr next,.bind (expect_iff.mpr ⟨seen,rfl⟩) ?_⟩
  rw [Runs.read_iff,ite_eq_left closed]
  exact .done

def take (p : Layout) (v : Objects.Value) : Code (World S) Unit :=
  (resume p).bind fun i =>
    (expect i doneKey (.primitive (.flag false))).bind fun _ => expect i valueKey v

theorem take_iff {p v} {w t : World S} : Runs machine (take p v) w () t ↔
    ∃ i, Indexed.Step (Indexed.plain p) w (i,t) ∧ ArrayBody.active t i v := by
  rw [take,Runs.bind_iff]
  constructor
  · rintro ⟨i,_,called,rest⟩
    obtain ⟨_,_,flag,read⟩ := Runs.bind_iff.mp rest
    obtain ⟨active,rfl⟩ := expect_iff.mp flag
    obtain ⟨item,rfl⟩ := expect_iff.mp read
    exact ⟨i,resume_iff.mp called,active,item⟩
  rintro ⟨i,next,active,item⟩
  exact ⟨i,t,resume_iff.mpr next,
    .bind (expect_iff.mpr ⟨active,rfl⟩) (expect_iff.mpr ⟨item,rfl⟩)⟩

end JsProof.Flow.IndexedLoop
