import FlowCallbackScope
import FlowLinearStore

/-! Statement composition and frame-preserving local updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Entry

open Profile (Call Store)
open Objects.ArrayCallback (Ops Trail Event)
open Observation (exit)
variable {S F A : Type}

variable {body : Body S F} {h : Store S} {obs : Option (Store S)}

theorem Change.pure : Change body h (.done ()) (some h) := by
  intro log t
  constructor
  · rintro ⟨seen,ran⟩; cases ran; rfl
  · intro eq; cases eq; exact ⟨_,.done⟩

theorem Change.blocked (why : String) : Change body h (.blocked why) none := by
  intro log t
  constructor
  · rintro ⟨seen,ran⟩; cases ran
  · intro no; cases no

theorem Change.localStep {p : Linear.Code (Store S) Unit} (law : Linear.store p h = obs) :
    Change body h (includeHeap p) obs := by
  intro log t
  rw [← law]
  rw [Account.localStep (body := body) (p := p) (h := h) rfl log () t]
  rw [← Linear.runs_iff,Linear.store_iff]

theorem Change.thenDo {x y : Code S F Unit} {next : Store S → Option (Store S)}
    (left : Change body h x obs)
    (right : ∀ t, Change body t y (next t)) :
    Change body h (x.bind fun _ => y) (obs.bind next) := by
  intro log t
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨_,⟨u,ls⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨u,(left log u).mp ⟨ls,first⟩,(right u ls t).mp ⟨seen,last⟩⟩
  · rintro ⟨u,first,last⟩
    obtain ⟨ls,first⟩ := (left log u).mpr first
    obtain ⟨seen,last⟩ := (right u ls t).mpr last
    exact ⟨seen,first.bind last⟩

theorem Change.trace {x : Code S F Unit} (ok : Change body h x obs)
    (log : List Event) (t : Store S) :
    (∃ seen, VM.Trace (machine body).expand (VM.start x ⟨h,log⟩)
      (VM.start (.done ()) ⟨t,seen⟩)) ↔ obs = some t := by
  rw [← ok log t]
  exact exists_congr fun _ => VM.execution_iff

end JsProof.Flow.Callback.Entry
