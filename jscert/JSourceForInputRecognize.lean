import JSourceForInputAgreement

/-! Recognize this fragment by its parsed function body and parameter list. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

def GuardInput.recognize : Flow.Module → Option Bool
  | [⟨"spin",["x"],true,[.forLoop (.ident "x") (.lit (.primitive .undef))
       (.block [])]⟩] => some false
  | [⟨"spin",["x"],true,[.forLoop (.ident "x") (.lit (.primitive .undef))
       (.block [.nextLoop])]⟩] => some true
  | _ => none

theorem GuardInput.recognize_iff (m : Flow.Module) (jump : Bool) :
    GuardInput.recognize m = some jump ↔ m = GuardInput.program jump := by
  constructor
  · intro h
    unfold GuardInput.recognize at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h
  · rintro rfl
    cases jump <;> rfl

def GuardInput.accept (src : String) : Option Bool :=
  match Flow.parse src with
  | .ok m => GuardInput.recognize m
  | .error _ => none

theorem GuardInput.accept_iff (src : String) (jump : Bool) :
    GuardInput.accept src = some jump ↔ Flow.parse src = .ok (GuardInput.program jump) := by
  unfold GuardInput.accept
  cases Flow.parse src <;> simp [GuardInput.recognize_iff]


def GuardInput.lower (m : Flow.Module) :=
  (GuardInput.recognize m).map GuardInput.statement

theorem GuardInput.lowered {src : String} {jump : Bool}
    (accepted : GuardInput.accept src = some jump) :
    ∃ m, Flow.parse src = .ok m ∧ GuardInput.lower m = some (GuardInput.statement jump) ∧
      m = GuardInput.program jump := by
  have recognized := (GuardInput.recognize_iff _ jump).mpr rfl
  refine ⟨_,(GuardInput.accept_iff src jump).mp accepted,?_,rfl⟩
  rw [GuardInput.lower,recognized]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.recognize_iff
#print axioms JsProof.JSCert.Source.GuardInput.accept_iff
#print axioms JsProof.JSCert.Source.GuardInput.lowered
