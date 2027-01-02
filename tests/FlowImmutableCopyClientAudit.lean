import JModelImmutableDataViewGate
import JModelImmutableDataViewRead
import JModelImmutableDataViewWrite
import JModelImmutableDataViewFile
import JModelImmutableCopyPaint
import JModelImmutableCopyBytes
import JModelImmutableCopyCell
import JModelImmutableCopyFile
import JModelImmutableWindowGate
import JModelImmutableWindowHooks
import JModelImmutableWindowCall
import JModelImmutableWindowSteps
import JModelImmutableWindowFile

#print axioms JsProof.JSCert.Registered.ImmutableDataViewGate.effect_eq
#print axioms JsProof.JSCert.Registered.ImmutableDataViewGate.converted
#print axioms JsProof.JSCert.Registered.ImmutableDataViewGate.exact_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewGate.denied
#print axioms JsProof.JSCert.Registered.ImmutableDataViewRead.read_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewRead.sample_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewRead.comparable
#print axioms JsProof.JSCert.Registered.ImmutableDataViewRead.receipts_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewWrite.completed
#print axioms JsProof.JSCert.Registered.ImmutableDataViewWrite.safe
#print axioms JsProof.JSCert.Registered.ImmutableDataViewWrite.public_error
#print axioms JsProof.JSCert.Registered.ImmutableDataViewWrite.control
#print axioms JsProof.JSCert.Registered.ImmutableDataViewFile.caught_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableDataViewFile.file
#print axioms JsProof.JSCert.Registered.ImmutableDataViewFile.contrast
#print axioms JsProof.JSCert.Registered.ImmutableCopyPaint.relabel
#print axioms JsProof.JSCert.Registered.ImmutableCopyPaint.advance
#print axioms JsProof.JSCert.Registered.ImmutableCopyPaint.paints
#print axioms JsProof.JSCert.Registered.ImmutableCopyPaint.last_store
#print axioms JsProof.JSCert.Registered.ImmutableCopyPaint.painted_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyBytes.moved_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyBytes.saved_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyBytes.byte
#print axioms JsProof.JSCert.Registered.ImmutableCopyCell.step_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyCell.trial_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyCell.check_bytes
#print axioms JsProof.JSCert.Registered.ImmutableCopyFile.schedule_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableCopyFile.file
#print axioms JsProof.JSCert.Registered.ImmutableCopyFile.all_bytes
#print axioms JsProof.JSCert.Registered.ImmutableWindowGate.hook
#print axioms JsProof.JSCert.Registered.ImmutableWindowGate.effect_eq
#print axioms JsProof.JSCert.Registered.ImmutableWindowGate.trace
#print axioms JsProof.JSCert.Registered.ImmutableWindowGate.complete
#print axioms JsProof.JSCert.Registered.ImmutableWindowHooks.put_eq
#print axioms JsProof.JSCert.Registered.ImmutableWindowHooks.changes_eq
#print axioms JsProof.JSCert.Registered.ImmutableWindowHooks.changes_iff
#print axioms JsProof.JSCert.Registered.ImmutableWindowHooks.realizes
#print axioms JsProof.JSCert.Registered.ImmutableWindowHooks.invokes
#print axioms JsProof.JSCert.Registered.ImmutableWindowCall.invoke_eq
#print axioms JsProof.JSCert.Registered.ImmutableWindowCall.invoked
#print axioms JsProof.JSCert.Registered.ImmutableWindowCall.success
#print axioms JsProof.JSCert.Registered.ImmutableWindowSteps.primitive
#print axioms JsProof.JSCert.Registered.ImmutableWindowSteps.steps
#print axioms JsProof.JSCert.Registered.ImmutableWindowSteps.preserved
#print axioms JsProof.JSCert.Registered.ImmutableWindowFile.initial_iff
#print axioms JsProof.JSCert.Registered.ImmutableWindowFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableWindowFile.split
#print axioms JsProof.JSCert.Registered.ImmutableWindowFile.call_at
#print axioms JsProof.JSCert.Registered.ImmutableWindowFile.file
