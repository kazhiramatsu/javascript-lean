import FlowTypedCtorBufferEarly

/-!
Every callback starts from a fresh buffer. A pre-detached input
and detachment during conversion are different operations, both
counted. A shared backing cannot participate in a detach-capable job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def allocate (host : Bool) (e : Element) (b : Backing) (gone : Bool) : Code Unit State :=
  Flow.Linear.require (b.bytes e ≤ 131072) <|
  Flow.Linear.require (b.shared = true → host = false ∧ b.resizable = false) <|
  let live : State := ⟨.live (b.bytes e),0⟩
  if gone then .done live.drop else .done live

theorem initial_iff {gone : Bool} :
    Trace (allocate host e b gone) () s () ↔ permitted host e b ∧ start e b gone = s := by
  rw [Trace,Flow.VM.execution_iff,allocate,require_iff,require_iff,permitted,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases gone <;> exact Flow.Runs.done_iff.trans (and_iff_left rfl)

def body (host : Bool) (e : Element) : Body → Code Unit Unit
  | .sizes args => Flow.Linear.require (host = false) (sizes e args)
  | .prototype n => Flow.Linear.require (host = false) (poisoned n)
  | .window b gone checks => (allocate host e b gone).bind fun first =>
      (isolate first (window host e b checks)).bind fun _ => .done ()

theorem body_iff {contents : Body} :
    Trace (body host e contents) () () () ↔ Performed host e contents := by
  cases contents with
  | sizes args =>
    rw [Trace,Flow.VM.execution_iff,body,require_iff,Performed]
    exact and_congr_right fun _ => Flow.VM.execution_iff.symm.trans sizes_iff
  | prototype n =>
    rw [Trace,Flow.VM.execution_iff,body,require_iff,Performed]
    exact and_congr_right fun _ => Flow.VM.execution_iff.symm.trans poisoned_iff
  | window b gone steps =>
    rw [Trace,Flow.VM.execution_iff,body,Flow.Runs.bind_iff,Performed,← sequence_iff]
    constructor
    · rintro ⟨s,⟨⟩,first,rest⟩
      obtain ⟨permission,rfl⟩ := initial_iff.mp (Flow.VM.execution_iff.mpr first)
      obtain ⟨⟨log,t⟩,⟨⟩,trace,_⟩ := Flow.Runs.bind_iff.mp rest
      exact ⟨permission,log,t,Flow.VM.execution_iff.mpr (isolate_iff.mp trace).1⟩
    · rintro ⟨ok,log,t,trace⟩
      exact ⟨_,(),Flow.VM.execution_iff.mp (initial_iff.mpr ⟨ok,rfl⟩),Flow.Runs.bind_iff.mpr
        ⟨(log,t),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp trace,rfl⟩,.done⟩⟩

theorem visit_iff :
    Trace (body host e p.body) () () () ↔ Visit host p e :=
  body_iff.trans ⟨fun ok => ⟨TypedCtorProto.ready e,ok⟩,fun visit => visit.observed⟩

end JsProof.Test262.TypedCtorBufferComposition
