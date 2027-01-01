import FlowVectorScope

/-! In each block the fixture variables are shared across calls.
Changing the strictness only affects the target selected by a probe. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardComposition
open Objects.FunctionDispatch (Invoke)
open FunctionCallVectors
open DescriptorScripts (Store)
open Objects.FunctionSurface (V)
open Flow.Observation (exit record)
open Flow.LocalRealm (isolated modify)

def step (g : Scope) : Action → Script Saved Unit
  | .receiver v => modify fun w => {w with receiver := v}
  | .constructorVar k => modify fun w => {w with kind := some k}
  | .list vs => modify fun w => {w with entries := some vs}
  | .invoke xs => attempt g.strict (probe g) (firstRest xs).1 (.call (firstRest xs).2)

def blockCode (g : Scope) := Flow.Series.compile (step g)
variable {s t : Saved × Store} {g : Scope} {xs : List Action} {p : FunctionCallVectors.Program}

theorem shift_iff {L : Type} {s t : L × Store} {f : L → L} {code : Script L Unit} :
    (∃ u, Flow.Runs (machine L) (modify f) s () u ∧
      Flow.Runs (machine L) code u () t) ↔
    Flow.Runs (machine L) code (f s.1,s.2) () t := by
  constructor
  · rintro ⟨_,first,last⟩
    rw [Flow.LocalRealm.modify_iff.mp first]
    exact last
  · exact fun h => ⟨_,Flow.LocalRealm.modify_iff.mpr rfl,h⟩

theorem phase_iff :
    Flow.Runs (machine Saved) (blockCode g xs) s () t ↔
      FunctionCallVectors.run g xs s.1 = some t.1 ∧ s.2 = t.2 := by
  unfold blockCode
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty,FunctionCallVectors.run,Option.some.injEq]
    exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,fun h => Prod.ext h.1 h.2⟩
  | cons a tail ih =>
    rw [Flow.Series.cons]
    cases a with
    | receiver | constructorVar | list =>
      rw [step,shift_iff,ih,FunctionCallVectors.run]
    | invoke args =>
      rw [step,FunctionCallVectors.run]
      cases pair : firstRest args with
      | mk arg items =>
        dsimp only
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

def program (p : FunctionCallVectors.Program) : Script Saved Unit :=
  (blockCode ⟨false,some p.sloppyCount⟩ p.first).bind fun _ =>
  (blockCode ⟨true,some p.strictCount⟩ p.second).bind fun _ =>
  (blockCode ⟨false,none⟩ p.third).bind fun _ =>
  blockCode ⟨true,none⟩ p.fourth

def Completed (p : FunctionCallVectors.Program) (endState : Saved) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program p) ({},realm))
    (Flow.VM.start (.done ()) (endState,realm))

theorem completed_iff {endState : Saved} :
    Completed p endState ↔ execute p = some endState := by
  rw [Completed,Flow.VM.execution_iff,program,Flow.Runs.bind_iff,execute]
  constructor
  · rintro ⟨⟨⟩,u,a,more⟩
    obtain ⟨⟨⟩,v,b,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨⟨⟩,w,c,d⟩ := Flow.Runs.bind_iff.mp more
    exact Objects.Assign.bind_some_iff.mpr ⟨u.1,(phase_iff.mp a).1,
      Objects.Assign.bind_some_iff.mpr ⟨v.1,(phase_iff.mp b).1,
        Objects.Assign.bind_some_iff.mpr ⟨w.1,(phase_iff.mp c).1,(phase_iff.mp d).1⟩⟩⟩
  · intro done
    obtain ⟨u,a,more⟩ := Objects.Assign.bind_some_iff.mp done
    obtain ⟨v,b,more⟩ := Objects.Assign.bind_some_iff.mp more
    obtain ⟨w,c,d⟩ := Objects.Assign.bind_some_iff.mp more
    exact ⟨(),(u,realm),phase_iff.mpr ⟨a,rfl⟩,Flow.Runs.bind
      ((phase_iff (t := (v,realm))).mpr ⟨b,rfl⟩) (Flow.Runs.bind
        ((phase_iff (t := (w,realm))).mpr ⟨c,rfl⟩) (phase_iff.mpr ⟨d,rfl⟩))⟩

end JsProof.Test262.ForwardComposition
