import FlowCallFile
import Test262FunctionApplyVectors

/-! Apply's first two regions share the same isolated-call algorithm as
call. Keep the actual receiver and constructor variables across regions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyVectorComposition
open Objects.FunctionDispatch (Invoke)
open FunctionApplyVectors
open Objects.FunctionSurface (V)
open Flow.Observation (exit)
open ForwardComposition (Script machine attempt attempt_iff)
open DescriptorScripts (Store)
open Flow.LocalRealm (modify)

def step (q : Scope) (boxed : Bool) : Action → Script Saved Unit
  | .save v => modify fun w => {w with value := v}
  | .setBox k => modify fun w => {w with kind := some k}
  | .call strict arg array => attempt strict (fun s => expected q s boxed strict) arg (.apply array)

def blockCode (q : Scope) (boxed : Bool) := Flow.Series.compile (step q boxed)

variable {s t : Saved × Store} {q : Scope} {xs : List Action} {boxed : Bool}

theorem phase_iff :
    Flow.Runs (machine Saved) (blockCode q boxed xs) s () t ↔
      FunctionApplyVectors.run q boxed xs s.1 = some t.1 ∧ s.2 = t.2 := by
  unfold blockCode
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty,FunctionApplyVectors.run,Option.some.injEq]
    exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,fun h => Prod.ext h.1 h.2⟩
  | cons a tail ih =>
    rw [Flow.Series.cons]
    cases a with
    | save | setBox =>
      rw [step,ForwardComposition.shift_iff,ih,FunctionApplyVectors.run]
    | call strict arg array =>
      rw [step,FunctionApplyVectors.run]
      constructor
      · rintro ⟨u,one,rest⟩
        obtain ⟨p,found,ok,rfl⟩ := attempt_iff.mp one
        obtain ⟨done,same⟩ := ih.mp rest
        exact ⟨Objects.Assign.bind_some_iff.mpr ⟨p,found,
          DescriptorScripts.guard_then.mpr ⟨ok,done⟩⟩,same⟩
      · rintro ⟨done,same⟩
        obtain ⟨p,found,more⟩ := Objects.Assign.bind_some_iff.mp done
        obtain ⟨ok,tail⟩ := DescriptorScripts.guard_then.mp more
        exact ⟨s,attempt_iff.mpr ⟨p,found,ok,rfl⟩,ih.mpr ⟨tail,same⟩⟩

def blocks (q : Scope) : Script Saved Unit :=
  (blockCode q false q.phase1).bind fun _ => blockCode q true q.phase2

def Ready (q : Scope) (endState : Saved) :=
  Flow.VM.Trace ForwardComposition.expansion
    (Flow.VM.start (blocks q) ({},FunctionCallVectors.realm))
    (Flow.VM.start (.done ()) (endState,FunctionCallVectors.realm))

theorem ready_iff {endState : Saved} :
    Ready q endState ↔ prefixCheck q = some endState := by
  rw [Ready,Flow.VM.execution_iff,blocks,Flow.Runs.bind_iff,prefixCheck]
  constructor
  · rintro ⟨⟨⟩,w,a,b⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨w.1,(phase_iff.mp a).1,(phase_iff.mp b).1⟩
  · intro done
    obtain ⟨u,a,b⟩ := Objects.Assign.bind_some_iff.mp done
    exact ⟨(),(u,FunctionCallVectors.realm),phase_iff.mpr ⟨a,rfl⟩,phase_iff.mpr ⟨b,rfl⟩⟩

end JsProof.Test262.ApplyVectorComposition
