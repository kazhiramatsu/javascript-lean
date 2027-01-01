import FlowInput
namespace UserProof
open JsProof.Flow

def contracts : Contracts := [single "id" (fun v => v) (fun _ => True) .ok]

theorem checked : Verified FlowInput.program contracts := by
  refine ⟨(by intro h; cases h), (by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact single_live (x := .undef) trivial trivial
  · apply single_body (fun _ _ e => e)
    intro h r v _
    exact ⟨_,_,.read .done,rfl,rfl⟩
end UserProof
