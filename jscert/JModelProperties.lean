import JModelPipeline
import FlowBoundCalls
import FlowBoundMetaFile
import FlowBoundSurfaceFile
import FlowBoundRelay
import FlowBoundTargets
import FlowBoundBuiltins
import FlowPropertiesFile
import FlowDescriptorsFile

/-!
The replay parser is part of the machine. Keep the profile's original
helper bit, the nonempty property check, and the singleton construction
grammar. Each continuation receives the evidence for that exact parse.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode helper : Bool} {src : String}

theorem properties {table} :
    Properties.Pass table mode src ↔
      Accepted sys s Values.Source.lexAll Properties.parse mode src
        (fun ss => ss ≠ [] ∧ PropertyComposition.Success table ss) := by
  rw [accepted_iff, ← PropertyComposition.pass_iff]
  rfl

theorem descriptors :
    DescriptorScripts.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll DescriptorScripts.parse mode src
        (Descriptors.Completes mode helper) := by
  rw [accepted_iff, ← Descriptors.pass_iff]
  rfl

theorem bound_calls :
    BoundInvocation.Pass mode src ↔
      Accepted sys s BoundInvocation.lexAll BoundInvocation.parse mode src
        (BoundCalls.Accepted mode) := by
  rw [accepted_iff, ← BoundCalls.pass_iff]
  rfl

theorem bound_surface :
    BoundSurface.Pass mode src ↔
      Accepted sys s BoundSurface.lexAll BoundSurface.parse mode src
        BoundCommands.Accepted := by
  rw [accepted_iff, ← BoundCommands.pass_iff]
  rfl

theorem bound_dispatch :
    BoundDispatch.Pass mode src ↔
      Accepted sys s BoundDispatch.lexAll BoundDispatch.parse mode src
        BoundRelay.Accepted := by
  rw [accepted_iff, ← BoundRelay.pass_iff]
  rfl

theorem bound_metadata :
    BoundMetadata.Pass helper mode src ↔
      Accepted sys s BoundMetadata.lexAll BoundMetadata.parse mode src
        (BoundLinks.Accepted helper) := by
  rw [accepted_iff, ← BoundLinks.pass_iff]
  constructor
  · rintro ⟨ts,p,lex,clean,read,ran⟩
    exact ⟨ts,p,lex,DescriptorScripts.guard_then.mpr ⟨clean,read⟩,ran⟩
  · rintro ⟨ts,p,lex,parsed,ran⟩
    obtain ⟨clean,read⟩ := BoundMetadata.parsed parsed
    exact ⟨ts,p,lex,clean,read,ran⟩

theorem bound_intrinsic :
    BoundIntrinsic.Pass helper mode src ↔
      Accepted sys s BoundIntrinsic.lexAll BoundIntrinsic.parse mode src
        (BoundBuiltins.Accepted helper) := by
  rw [accepted_iff, ← BoundBuiltins.pass_iff]
  constructor
  · rintro ⟨ts,p,lex,clean,read,ran⟩
    exact ⟨ts,p,lex,DescriptorScripts.guard_then.mpr ⟨clean,read⟩,ran⟩
  · rintro ⟨ts,p,lex,parsed,ran⟩
    obtain ⟨clean,read⟩ := BoundIntrinsic.parsed parsed
    exact ⟨ts,p,lex,clean,read,ran⟩

theorem bound_new_target :
    BoundNewTarget.Pass helper mode src ↔
      helper = false ∧ Accepted sys s BoundNewTarget.lexAll BoundNewTarget.parse mode src
        (fun p => ∃ c, p = [c] ∧ BoundTargets.Accepted c) := by
  rw [accepted_iff, ← BoundTargets.pass_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ts,c,lex,read,ran⟩
    exact ⟨ts,[c],lex,Objects.Assign.bind_some_iff.mpr ⟨c,read,rfl⟩,c,rfl,ran⟩
  · rintro ⟨ts,p,lex,parsed,c,rfl,ran⟩
    obtain ⟨d,read,eq⟩ := BoundNewTarget.parsed parsed
    cases eq
    exact ⟨ts,c,lex,read,ran⟩

end JsProof.JSCert.Registered.Files
