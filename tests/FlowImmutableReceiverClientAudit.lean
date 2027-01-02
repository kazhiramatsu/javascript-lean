import JModelImmutableAtomicGate
import JModelImmutableAtomicFile
import JModelImmutableMachine
import JModelImmutableBrand
import JModelImmutableBrandFile
import JModelImmutableSurfaceProbe
import JModelImmutableSurfaceMethod
import JModelImmutableSurfaceFile
import JModelImmutableTransfer
import JModelImmutableProtectStep
import JModelImmutableProtectFile

#print axioms JsProof.JSCert.Registered.ImmutableAtomicGate.enter
#print axioms JsProof.JSCert.Registered.ImmutableAtomicGate.blocked
#print axioms JsProof.JSCert.Registered.ImmutableAtomicGate.invoke_iff
#print axioms JsProof.JSCert.Registered.ImmutableAtomicFile.observe
#print axioms JsProof.JSCert.Registered.ImmutableAtomicFile.order
#print axioms JsProof.JSCert.Registered.ImmutableAtomicFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableAtomicFile.file
#print axioms JsProof.JSCert.Registered.ImmutableMachine.query
#print axioms JsProof.JSCert.Registered.ImmutableMachine.update
#print axioms JsProof.JSCert.Registered.ImmutableMachine.next
#print axioms JsProof.JSCert.Registered.ImmutableMachine.action
#print axioms JsProof.JSCert.Registered.ImmutableMachine.source
#print axioms JsProof.JSCert.Registered.ImmutableBrand.invokes
#print axioms JsProof.JSCert.Registered.ImmutableBrand.refuses
#print axioms JsProof.JSCert.Registered.ImmutableBrand.one_effect
#print axioms JsProof.JSCert.Registered.ImmutableBrand.observed
#print axioms JsProof.JSCert.Registered.ImmutableBrandFile.walk_iff
#print axioms JsProof.JSCert.Registered.ImmutableBrandFile.seen_iff
#print axioms JsProof.JSCert.Registered.ImmutableBrandFile.every
#print axioms JsProof.JSCert.Registered.ImmutableBrandFile.file
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceProbe.read_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceProbe.finish_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceProbe.probe_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceProbe.metadata_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceProbe.deletes
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceMethod.accessor_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceMethod.method_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceMethod.removed
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceFile.construct_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableSurfaceFile.file
#print axioms JsProof.JSCert.Registered.ImmutableTransfer.effect_eq
#print axioms JsProof.JSCert.Registered.ImmutableTransfer.exact_iff
#print axioms JsProof.JSCert.Registered.ImmutableTransfer.transition
#print axioms JsProof.JSCert.Registered.ImmutableTransfer.frozen
#print axioms JsProof.JSCert.Registered.ImmutableTransfer.detached
#print axioms JsProof.JSCert.Registered.ImmutableProtectStep.request_iff
#print axioms JsProof.JSCert.Registered.ImmutableProtectStep.skips
#print axioms JsProof.JSCert.Registered.ImmutableProtectStep.rejects
#print axioms JsProof.JSCert.Registered.ImmutableProtectStep.reenter
#print axioms JsProof.JSCert.Registered.ImmutableProtectStep.built
#print axioms JsProof.JSCert.Registered.ImmutableProtectFile.trace
#print axioms JsProof.JSCert.Registered.ImmutableProtectFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ImmutableProtectFile.file
