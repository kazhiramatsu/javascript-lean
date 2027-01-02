import JModelSpelled
import FlowPropertyFile
import FlowTypedArrayPropertyFile

/-!
A property sample uses the complete source reconstructed from an
untrusted proposal. The spelling must agree byte for byte with the
script body. Each alias starts its own cursor in the same history.
Typed accessors keep the heap, resolved location and expected result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

open PropertyEscapes.Composition in
theorem unicode_property :
    PropertyEscapes.Pass mode src ↔
      ∃ p, Accepted sys s (fun text => .ok text) (spelled PropertyEscapes.Program.source p)
        mode src (fun q => ∀ w, File q w (observed q w)) := by
  refine exists_congr fun _ => ?_
  rw [all_states,spelling_iff]

theorem typed_location :
    TypedArrayProperties.Pass mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) TypedArrayProperties.parse mode src
        (fun p => ∃ h site value, TypedArrayPropertyComposition.File p h site value) := by
  rw [← TypedArrayPropertyComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,h,site,v,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,h,site,v,ran⟩
  · rintro ⟨ts,p,lex,parsed,h,site,v,ran⟩
    exact ⟨ts,p,h,site,v,lex,parsed,ran⟩

end JsProof.JSCert.Registered.Files
