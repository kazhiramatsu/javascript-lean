import JRestoreNative

/-! Reusable payload certificates for repeated syntax at the raw boundary.
A proof referring directly to the evaluated payload can force the elaborator
to unfold the operation table at every use. Keep each operation applied to
its original arguments in the public type and reduce it here once. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

theorem constantUndef : Payload (op {} "undef" []) := undefinedPayload

theorem constantPrimUndef : Payload (op {} "prim_undef" []) := undefinedPayload

theorem constantNull : Payload (op {} "null" []) := payload_literal .null

theorem constantPrimNull : Payload (op {} "prim_null" []) := payload_literal .null

theorem constantTrue : Payload (op {} "true" []) := payload_literal (.flag true)

theorem constantFalse : Payload (op {} "false" []) := payload_literal (.flag false)

theorem constantZero : Payload (op {} "JsNumber.zero" []) :=
  payload_literal (.number .posZero)

theorem constantEmpty : Payload (op {} "\"\"" []) := textPayload ""

theorem constantTextUndefined : Payload (op {} "\"undefined\"" []) := textPayload "undefined"

theorem constantError : Payload (op {} "\"Error\"" []) := textPayload "Error"

theorem constantComma : Payload (op {} "\",\"" []) := textPayload ","

def writtenFlag (b : Bool) :=
  if b then op {} "true" [] else op {} "false" []

theorem writtenFlag_eq (b : Bool) : writtenFlag b = flag b := by
  cases b <;> rfl

theorem writtenFlags {x : T} (v : Boxed x) (w e c : Bool) :
    Payload (op {} "attributes_data_intro" [x,writtenFlag w,writtenFlag e,writtenFlag c]) := by
  simp only [writtenFlag_eq]
  exact boxedFlags v w e c

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.constantUndef
#print axioms JsProof.JSCert.Restore.constantPrimUndef
#print axioms JsProof.JSCert.Restore.constantNull
#print axioms JsProof.JSCert.Restore.constantPrimNull
#print axioms JsProof.JSCert.Restore.constantTrue
#print axioms JsProof.JSCert.Restore.constantFalse
#print axioms JsProof.JSCert.Restore.constantZero
#print axioms JsProof.JSCert.Restore.constantEmpty
#print axioms JsProof.JSCert.Restore.constantTextUndefined
#print axioms JsProof.JSCert.Restore.constantError
#print axioms JsProof.JSCert.Restore.constantComma
#print axioms JsProof.JSCert.Restore.writtenFlag_eq
#print axioms JsProof.JSCert.Restore.writtenFlags
