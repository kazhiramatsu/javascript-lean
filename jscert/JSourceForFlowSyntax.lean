import FlowProgress
import Test262Reflexivity

/-! Parse both omitted and literal guards using the source parser for JavaScript modules. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

def ParsedFor.source (explicit jump : Bool) :=
  "export function spin() { for (" ++ (if explicit then "; true;" else ";;") ++
    ") {" ++ (if jump then " continue;" else "") ++ " } }"

def ParsedFor.body (jump : Bool) : Flow.Stmt :=
  .block (if jump then [.nextLoop] else [])

def ParsedFor.program (jump : Bool) : Flow.Module :=
  [⟨"spin",[],true,[.forLoop (.lit (Flow.flag true)) (.lit .undef) (ParsedFor.body jump)]⟩]

theorem ParsedFor.parsed (explicit jump : Bool) :
    Flow.parse (ParsedFor.source explicit jump) = .ok (ParsedFor.program jump) := by
  cases explicit <;> cases jump <;> kernel_rfl

def ParsedFor.recognize : Flow.Module → Option Bool
  | [⟨"spin",[],true,[.forLoop (.lit (.primitive (.flag true))) (.lit (.primitive .undef))
       (.block [])]⟩] => some false
  | [⟨"spin",[],true,[.forLoop (.lit (.primitive (.flag true))) (.lit (.primitive .undef))
       (.block [.nextLoop])]⟩] => some true
  | _ => none

theorem ParsedFor.recognize_iff (m : Flow.Module) (jump : Bool) :
    ParsedFor.recognize m = some jump ↔ m = ParsedFor.program jump := by
  constructor
  · intro h
    unfold ParsedFor.recognize at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h
  · rintro rfl
    cases jump <;> rfl

def ParsedFor.accept (src : String) : Option Bool :=
  match Flow.parse src with
  | .ok m => ParsedFor.recognize m
  | .error _ => none

theorem ParsedFor.accept_iff (src : String) (jump : Bool) :
    ParsedFor.accept src = some jump ↔ Flow.parse src = .ok (ParsedFor.program jump) := by
  unfold ParsedFor.accept
  cases Flow.parse src <;> simp [ParsedFor.recognize_iff]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ParsedFor.parsed
#print axioms JsProof.JSCert.Source.ParsedFor.recognize_iff
#print axioms JsProof.JSCert.Source.ParsedFor.accept_iff
