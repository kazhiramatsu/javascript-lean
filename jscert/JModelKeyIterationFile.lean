import JModelKeyIterationSnapshot
import JModelPipeline

/-!
A receiver copy, the requested snapshot, and the loop over its result
share their actual boundary heaps. The array shape follows from the
execution. The file theorem needs no independently assumed result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyVisit
open Test262 Test262.KeyIteration
open Objects (ObjectId Heap)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
open Values (Text)
variable {h t u : KeyIteration.World} {xs ys : List KeyIteration.Setup} {i j : ObjectId}
  {temp : Option ObjectId} {api : KeyIteration.API} {out : Objects.Enumerate.Trace KeyIteration.Context}
  {p : KeyIteration.Program} {strict : Bool} {src : String}

def Evidence (p : KeyIteration.Program) : Prop :=
  ∃ h i temp t out j, Configured initial p.setup h ∧
    Ends (resolveBase p.receiver p.api) h i h ∧ Copied h i p.goal.copies temp t ∧
    Collected t i p.api out ∧ out.result = .normal j ∧ Checked out.heap j temp p.goal

theorem evidence : Evidence p ↔ KeyIteration.Verified p := by
  constructor
  · rintro ⟨h,i,temp,t,out,j,setup,name,prior,seen,returned,tests⟩
    obtain ⟨found,valid⟩ := resolved.mp name
    exact ⟨h,i,temp,t,out,j,configured.mp setup,found,valid,copied.mp prior,
      collected.mp seen,returned,allocation seen returned,checked.mp tests⟩
  · rintro ⟨h,i,temp,t,out,j,setup,found,valid,prior,seen,returned,_,tests⟩
    exact ⟨h,i,temp,t,out,j,configured.mpr setup,resolved.mpr ⟨found,valid⟩,copied.mpr prior,
      collected.mpr seen,returned,checked.mpr tests⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) :
    KeyIteration.Pass strict src ↔
    Accepted sys s KeyIteration.lexAll KeyIteration.parse strict src Evidence := by
  rw [accepted_iff,KeyIteration.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl evidence.symm)

end JsProof.JSCert.Registered.KeyVisit
