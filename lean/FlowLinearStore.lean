import FlowLinear

/-!
Expose the store of a unit-returning plan as an optional result. A failed
prefix has no store to feed to its suffix. The equation for bind lets
stateful callbacks resume in precisely the store produced by their body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {W A : Type}

def store (x : Code W Unit) (s : W) : Option W := (effect x s).map Prod.snd

theorem store_effect (x : Code W Unit) (s : W) :
    effect x s = (store x s).map (Prod.mk ()) := by
  rw [store]
  cases effect x s with
  | none => rfl
  | some p => cases p; rfl

theorem store_iff {x : Code W Unit} {s t : W} :
    Runs machine x s () t ↔ store x s = some t := by
  rw [runs_iff,store_effect]
  cases store x s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some u => constructor <;> intro h <;> cases h <;> rfl

theorem store_trace {x : Code W Unit} {s t : W} :
    VM.Trace expansion (VM.start x s) (VM.start (.done ()) t) ↔ store x s = some t :=
  VM.execution_iff.trans store_iff

theorem resume (x : Code W Unit) (k : Code W A) (s : W) :
    effect (x.bind fun _ => k) s = (store x s >>= effect k) := by
  rw [sequence,store_effect]
  cases store x s <;> rfl

theorem store_bind (x : Code W A) (k : A → Code W Unit) (s : W) :
    store (x.bind k) s = (effect x s >>= fun r => store (k r.1) r.2) := by
  rw [store,sequence]
  cases effect x s <;> rfl

theorem store_then (x y : Code W Unit) (s : W) :
    store (x.bind fun _ => y) s = (store x s >>= store y) := by
  rw [store,resume]
  cases store x s <;> rfl

theorem store_read (k : W → Code W Unit) (s : W) :
    store (.read k) s = store (k s) s := rfl

theorem store_write (k : Code W Unit) (s t : W) :
    store (.write t k) s = store k t := rfl

theorem store_fetch (v : Option A) (k : A → Code W Unit) (s : W) :
    store (fetch v k) s = (v >>= fun a => store (k a) s) := by
  cases v <;> rfl

end JsProof.Flow.Linear
