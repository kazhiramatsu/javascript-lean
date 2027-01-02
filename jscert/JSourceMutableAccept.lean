import JSourceMutableRead

/-! Recognize exported functions by parsing. Check both guard and update names. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

def Param.recognize : Flow.Module → Option (List Param.Command)
  | [⟨"run",["x"],true,body⟩] => Param.read body
  | _ => none

theorem Param.recognize_iff (m : Flow.Module) (cmds : List Param.Command) :
    Param.recognize m = some cmds ↔ m = Param.program cmds := by
  constructor
  · intro h
    unfold Param.recognize at h
    split at h
    · rw [(Param.read_iff _ _).mp h]
      rfl
    · cases h
  · rintro rfl
    exact Param.decode_all cmds

def Param.accept (src : String) : Option (List Param.Command) :=
  match Flow.parse src with
  | .ok m => Param.recognize m
  | .error _ => none

theorem Param.accept_iff (src : String) (cmds : List Param.Command) :
    Param.accept src = some cmds ↔ Flow.parse src = .ok (Param.program cmds) := by
  unfold Param.accept
  cases Flow.parse src <;> simp [Param.recognize_iff]

def Param.example :=
  "export function run(x) { for (; x; x = false) { continue; } return x; }"

theorem Param.parsed :
    Param.accept Param.example = some [.reset true] := by kernel_rfl

def Param.mixed :=
  "export function run(x) { x = true; for (; x; x = false) { } x = false; " ++
  "for (; x; x = false) { continue; } return x; }"

theorem Param.mixed_ok :
    Param.accept Param.mixed = some [.write true,.reset false,.write false,.reset true] := by
  kernel_rfl

theorem Param.identity : Param.accept "export function run(x) { return x; }" = some [] := by
  kernel_rfl

theorem Param.wrong_name :
    Param.accept "export function run(x) { for (; x; y = false) { } return x; }" = none := by
  kernel_rfl

theorem Param.no_return :
    Param.accept "export function run(x) { x = false; }" = none := by kernel_rfl

theorem Param.potential_spin :
    Param.accept "export function run(x) { for (; x; x = true) { } return x; }" = none := by
  kernel_rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.recognize_iff
#print axioms JsProof.JSCert.Source.Param.accept_iff
#print axioms JsProof.JSCert.Source.Param.parsed
#print axioms JsProof.JSCert.Source.Param.mixed_ok
#print axioms JsProof.JSCert.Source.Param.identity
#print axioms JsProof.JSCert.Source.Param.wrong_name
#print axioms JsProof.JSCert.Source.Param.no_return
#print axioms JsProof.JSCert.Source.Param.potential_spin
