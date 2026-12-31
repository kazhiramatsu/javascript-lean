import Test262FunctionProxyMetadataTarget

/-! The ordinary path uses the same metadata operations as the existing bind interpreter, with a distinct wrapper allocation on every bind. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def Rebound (f t : Frame) :=
  ∃ s i u, Get FunctionSurface.call f.heap f.target (key "bind") (.object f.target) 4
      (.normal (.object 2),s) ∧
    Objects.BoundMetadata.Bound FunctionSurface.call f.target 0 s (.normal i,u) ∧
    t = ⟨u,f.target,some i⟩

theorem rebound {f t} (ok : applyBind f = some t) : Rebound f t := by
  obtain ⟨⟨tag,s⟩,access,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨yes,next⟩ := DescriptorScripts.guard_then.mp rest
      have two : i = 2 := of_decide_eq_true yes
      subst i
      obtain ⟨⟨result,u⟩,bound,eq⟩ := Assign.bind_some_iff.mp next
      cases result <;> cases eq
      exact ⟨s,_,u,get_iff.mpr access,Objects.BoundMetadata.bind_iff.mp bound,rfl⟩
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.FunctionProxyMetadata
