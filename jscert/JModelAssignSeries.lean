import JModelAssignDelivery
import JModelPipeline

/-! Lift any visit in an instruction list to both bounding heaps, and
find an actual invocation when the profile requires one. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.TransferVM
open Objects (Heap ObjectId Key Descriptor)
open Objects.Assign (Ops Request Event Trace Plan Executes)
open Flow (Runs)
open Flow.Linear (Code machine effect runs_iff sequence fetch insist)
open Flow.PropertyTransfer (Handler Handles Execution execution_iff)
variable {S A B : Type} {ops : Ops S} {port : Handler S} {h u t : Heap S}
  {p q : Plan A} {xs ys : List Event} {e : Event} {out : Objects.Completion A}

variable {C W : Type} {s u : W} {step : C → Code W Unit}
  {items left right : List C} {x : C} {test : C → Bool}

def Walk (step : C → Code W Unit) (s : W) (items : List C) (t : W) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile step items) s)
    (Flow.VM.start (.done ()) t)

theorem splice :
    Walk step s (left ++ x :: right) u ↔
      ∃ a b, Walk step s left a ∧ Runs machine (step x) a () b ∧ Walk step b right u := by
  unfold Walk
  rw [Flow.Series.trace_append]
  constructor
  · rintro ⟨a,one,more⟩
    rw [Flow.VM.execution_iff,Flow.Series.cons] at more
    obtain ⟨b,hit,last⟩ := more
    exact ⟨_,_,one,hit,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨a,b,first,hit,last⟩
    refine ⟨_,first,?_⟩
    rw [Flow.VM.execution_iff,Flow.Series.cons]
    exact ⟨_,hit,Flow.VM.execution_iff.mp last⟩

theorem position (hit : items.any test = true) :
    ∃ left x right, items = left ++ x :: right ∧ test x = true := by
  induction items with
  | nil => cases hit
  | cons x tail ih =>
    rw [List.any_cons] at hit
    cases flag : test x with
    | true => exact ⟨[],x,tail,rfl,flag⟩
    | false =>
      rw [flag] at hit
      obtain ⟨l,y,r,eq,ok⟩ := ih hit
      exact ⟨x::l,y,r,congrArg (x :: ·) eq,ok⟩

theorem selected (tr : Walk step s items u) (ok : items.any test = true) :
    ∃ l x r a b, items = l ++ x :: r ∧ test x = true ∧ Walk step s l a ∧
      Runs machine (step x) a () b ∧ Walk step b r u := by
  obtain ⟨l,x,r,rfl,yes⟩ := position ok
  obtain ⟨a,b,run⟩ := splice.mp tr
  exact ⟨_,_,_,_,_,rfl,yes,run⟩

end JsProof.JSCert.Registered.TransferVM
