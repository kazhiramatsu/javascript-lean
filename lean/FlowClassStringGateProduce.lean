import FlowClassStringGateOrigin

/-! The receiver is classified on the same heap returned by the initial call or construction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGate.GateFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine insist expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringCreation (initial boxes)
open StringCreation.CreationFlow (call call_iff)

theorem origin_iff {x r t} :
    Runs machine (origin x) initial r t ↔ Produced x r ∧ r.state = t := by
  constructor
  · intro run
    cases x with
    | intrinsic =>
      obtain ⟨fn,h,read,rest⟩ := Runs.bind_iff.mp run
      rw [Flow.Linear.runs_iff,StringMutation.MutationFlow.resolve_effect] at read
      rw [StringMutation.reference,StringMutation.read_iff.mpr StringCreation.linkage.1] at read
      cases read
      obtain ⟨_,last⟩ := Flow.Linear.insisting.mp rest
      rw [Runs.read_iff] at last
      cases last
      exact ⟨.intrinsic StringCreation.linkage.1,rfl⟩
    | string mode s =>
      cases mode with
      | false =>
        obtain ⟨out,h,hit,last⟩ := Runs.bind_iff.mp run
        cases out with
        | normal v =>
          cases v with
          | primitive d =>
            cases d with
            | text msg =>
              rw [Runs.read_iff] at last
              cases last
              exact ⟨.direct (call_iff.mp hit),rfl⟩
            | _ => cases last
          | _ => cases last
        | _ => cases last
      | true =>
        obtain ⟨out,h,hit,last⟩ := Runs.bind_iff.mp run
        cases out with
        | normal v =>
          cases v with
          | object i =>
            obtain ⟨a,b,rfl,rfl⟩ := wrapper_iff.mp last
            exact ⟨.constructed (call_iff.mp hit) a b,rfl⟩
          | _ => cases last
        | _ => cases last
    | object s =>
      obtain ⟨⟨out,log⟩,h,hit,last⟩ := Runs.bind_iff.mp run
      cases out with
      | normal i =>
        obtain ⟨a,b,rfl,rfl⟩ := wrapper_iff.mp last
        exact ⟨.coerced (log := log) (Flow.ObjectWrapper.execution_iff.mp
          (Flow.VM.execution_iff.mpr hit)) a b,rfl⟩
      | _ => cases last
  rintro ⟨made,rfl⟩
  cases made with
  | intrinsic first =>
    exact .bind (Flow.Linear.runs_iff.mpr ((StringMutation.MutationFlow.resolve_effect ..).trans
      (StringMutation.read_iff.mpr first)))
      (Flow.Linear.insisting.mpr ⟨decide_eq_true rfl,.read .done⟩)
  | direct ran => exact .bind (call_iff.mpr ran) (.read .done)
  | constructed ran a b => exact .bind (call_iff.mpr ran) (wrapper_iff.mpr ⟨a,b,rfl,rfl⟩)
  | coerced ran a b =>
    exact .bind (Flow.VM.execution_iff.mp (Flow.ObjectWrapper.execution_iff.mpr ran))
      (wrapper_iff.mpr ⟨a,b,rfl,rfl⟩)

end JsProof.Test262.StringGate.GateFlow
