import JModelPipeline
import JSourceReplay
import FlowClassStringExoticFile

/-!
All string profile acceptances have a source and descriptor observation
in the byte-index projection. The extra gate selects a trace that also
has JSCert steps. Keep this condition attached to the very same parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Strings
open Test262 Source
open Test262.DataViewNumericScan (lexCut)

variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode helpers : Bool} {powers : List (Nat × Nat)} {src : String}

theorem file :
    StringExotic.Pass helpers powers mode src ↔
      ∃ a b, Accepted sys s (lexCut a b) StringExotic.parse mode src
        (fun p => StringExotic.operands p = powers ∧ ByteIndex.Verified helpers p) := by
  constructor
  · rintro ⟨a,b,ts,p,lex,read,uses,ran⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,read,uses,ByteIndex.verified_iff.mpr ran⟩⟩
  · rintro ⟨a,b,run⟩
    obtain ⟨ts,p,lex,read,uses,ran⟩ := accepted_iff.mp run
    exact ⟨a,b,ts,p,lex,read,uses,ByteIndex.verified_iff.mp ran⟩

/-- Keep the parse fixed while moving between the string index model
    and the executable Flow program. Both use the same helper mode and
    determine powers from the program's actual subscripts. -/
theorem same_program {p : StringExotic.Program} :
    StringExotic.ExoticFlow.Complete helpers p ↔ ByteIndex.Verified helpers p :=
  StringExotic.ExoticFlow.complete_iff.trans ByteIndex.verified_iff.symm

theorem execution :
    StringExotic.ExoticFlow.Pass helpers powers mode src ↔
      ∃ a b, Accepted sys s (lexCut a b) StringExotic.parse mode src
        (fun p => StringExotic.operands p = powers ∧ ByteIndex.Verified helpers p) :=
  StringExotic.ExoticFlow.pass_iff.trans file

theorem paired :
    StringReplay.Pass helpers powers mode src ↔
      ∃ a b, Accepted sys s (lexCut a b) StringExotic.parse mode src
        (fun p => StringExotic.operands p = powers ∧
          ByteIndex.Verified helpers p ∧ StringReplay.gate p = true) := by
  constructor
  · rintro ⟨a,b,ts,p,lex,read,uses,ran⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,read,uses,
      ByteIndex.verified_iff.mpr ran.original,ran.covered⟩⟩
  · rintro ⟨a,b,run⟩
    obtain ⟨ts,p,lex,read,uses,ran,guarded⟩ := accepted_iff.mp run
    exact ⟨a,b,ts,p,lex,read,uses,
      StringReplay.complete_iff.mpr ⟨ByteIndex.verified_iff.mp ran,guarded⟩⟩

end JsProof.JSCert.Registered.Strings
