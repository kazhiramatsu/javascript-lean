import FlowArrayFromTarget

/-! The normal continuation can consume only an object result returned
at the completion phase. Its store is exactly the one at that frame. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}

variable {port : Port S} {i : ObjectId}

def expect : Phase × Objects.Completion Objects.Value → Option ObjectId
  | (.complete,.normal (.object i)) => some i
  | _ => none

theorem expect_iff {result : Phase × Objects.Completion Objects.Value} :
    expect result = some i ↔ result = (.complete,.normal (.object i)) := by
  constructor
  · obtain ⟨site,status⟩ := result
    cases site <;> intro hit <;> try cases hit
    cases status with
    | normal v => cases v <;> cases hit; rfl
    | _ => cases hit
  · rintro rfl; rfl

def success (port : Port S) (ctx : Context) (ops : Ops S) (fuel : Nat) :
    Code (Heap S) ObjectId :=
  (drive port ctx ops fuel .start).bind fun result => Linear.fetch (expect result) .done

theorem success_iff (ok : Models port ops) :
    Runs machine (success port ctx ops fuel) h i t ↔
      ArrayFrom.run ctx ops fuel h .start = some ⟨.complete,.normal (.object i),t⟩ := by
  rw [success,Runs.bind_iff,← bounded_iff ok,Bounded,VM.execution_iff]
  constructor
  · rintro ⟨value,mid,first,next⟩
    cases received : expect value with
    | none => rw [received] at next; cases next
    | some j =>
      rw [received] at next
      cases next
      cases expect_iff.mp received
      exact first
  · intro first
    exact ⟨(.complete,.normal (.object i)),t,first,.done⟩

theorem completed (ok : Models port ops)
    (ran : Runs machine (success port ctx ops fuel) h i t) :
    ArrayFrom.Runs ctx ops h .start ⟨.complete,.normal (.object i),t⟩ :=
  ArrayFrom.sound ((success_iff ok).mp ran)

end JsProof.Flow.FromPlan
