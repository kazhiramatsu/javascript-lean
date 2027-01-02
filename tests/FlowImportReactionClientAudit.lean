import JModelModuleFailureRead
import JModelModuleFailureChecks
import JModelModuleFailureCache
import JModelModuleFailureTurn
import JModelModuleFailureSeries
import JModelModuleFailureNotice
import JModelModuleErrored
import JModelModuleAwaitLiteral
import JModelModuleAwaitObject
import JModelModuleCoerceRead
import JModelModuleCoerceCast
import JModelModuleCoerceChecks
import JModelModuleCoerceClient
import JModelModuleCoerce

#print axioms JsProof.JSCert.Registered.FailureRead.caller_iff
#print axioms JsProof.JSCert.Registered.FailureRead.throwing_eq
#print axioms JsProof.JSCert.Registered.FailureRead.throw_iff
#print axioms JsProof.JSCert.Registered.FailureRead.constructed
#print axioms JsProof.JSCert.Registered.FailureRead.construct_iff
#print axioms JsProof.JSCert.Registered.FailureRead.site_iff
#print axioms JsProof.JSCert.Registered.FailureChecks.tick_eq
#print axioms JsProof.JSCert.Registered.FailureChecks.subscribe_eq
#print axioms JsProof.JSCert.Registered.FailureChecks.jobs_eq
#print axioms JsProof.JSCert.Registered.FailureChecks.test_eq
#print axioms JsProof.JSCert.Registered.FailureChecks.test_iff
#print axioms JsProof.JSCert.Registered.FailureChecks.fulfillment_fails
#print axioms JsProof.JSCert.Registered.FailureCache.start_eq
#print axioms JsProof.JSCert.Registered.FailureCache.publish_eq
#print axioms JsProof.JSCert.Registered.FailureCache.publish_iff
#print axioms JsProof.JSCert.Registered.FailureCache.transient
#print axioms JsProof.JSCert.Registered.FailureCache.reuse
#print axioms JsProof.JSCert.Registered.FailureTurn.reply_eq
#print axioms JsProof.JSCert.Registered.FailureTurn.step_eq
#print axioms JsProof.JSCert.Registered.FailureTurn.step_iff
#print axioms JsProof.JSCert.Registered.FailureSeries.nil_iff
#print axioms JsProof.JSCert.Registered.FailureSeries.last_iff
#print axioms JsProof.JSCert.Registered.FailureSeries.append
#print axioms JsProof.JSCert.Registered.FailureSeries.initial_iff
#print axioms JsProof.JSCert.Registered.FailureSeries.history
#print axioms JsProof.JSCert.Registered.FailureSeries.checkpoint
#print axioms JsProof.JSCert.Registered.FailureNotice.finish_iff
#print axioms JsProof.JSCert.Registered.FailureNotice.notified
#print axioms JsProof.JSCert.Registered.FailureNotice.client_iff
#print axioms JsProof.JSCert.Registered.FailureNotice.clean
#print axioms JsProof.JSCert.Registered.ErroredFile.evidence_iff
#print axioms JsProof.JSCert.Registered.ErroredFile.file
#print axioms JsProof.JSCert.Registered.ErroredFile.reason
#print axioms JsProof.JSCert.Registered.AwaitLiteral.tick_eq
#print axioms JsProof.JSCert.Registered.AwaitLiteral.publish_eq
#print axioms JsProof.JSCert.Registered.AwaitLiteral.wait_eq
#print axioms JsProof.JSCert.Registered.AwaitLiteral.wait_iff
#print axioms JsProof.JSCert.Registered.AwaitObject.request_iff
#print axioms JsProof.JSCert.Registered.AwaitObject.advanced
#print axioms JsProof.JSCert.Registered.AwaitObject.pair_iff
#print axioms JsProof.JSCert.Registered.AwaitObject.serial
#print axioms JsProof.JSCert.Registered.CoerceRead.member_iff
#print axioms JsProof.JSCert.Registered.CoerceRead.exports_iff
#print axioms JsProof.JSCert.Registered.CoerceRead.caller_iff
#print axioms JsProof.JSCert.Registered.CoerceRead.invoked
#print axioms JsProof.JSCert.Registered.CoerceCast.primitive_eq
#print axioms JsProof.JSCert.Registered.CoerceCast.convert_eq
#print axioms JsProof.JSCert.Registered.CoerceCast.convert_iff
#print axioms JsProof.JSCert.Registered.CoerceCast.from_method
#print axioms JsProof.JSCert.Registered.CoerceCast.separate
#print axioms JsProof.JSCert.Registered.CoerceCast.checks_iff
#print axioms JsProof.JSCert.Registered.CoerceChecks.compare_eq
#print axioms JsProof.JSCert.Registered.CoerceChecks.compare_iff
#print axioms JsProof.JSCert.Registered.CoerceChecks.allFour_eq
#print axioms JsProof.JSCert.Registered.CoerceChecks.allFour_iff
#print axioms JsProof.JSCert.Registered.CoerceChecks.observed_iff
#print axioms JsProof.JSCert.Registered.CoerceClient.stages_iff
#print axioms JsProof.JSCert.Registered.CoerceClient.ran_iff
#print axioms JsProof.JSCert.Registered.CoerceClient.finished_iff
#print axioms JsProof.JSCert.Registered.CoerceClient.methods
#print axioms JsProof.JSCert.Registered.CoerceFile.evidence_iff
#print axioms JsProof.JSCert.Registered.CoerceFile.file
#print axioms JsProof.JSCert.Registered.CoerceFile.selected
#print axioms JsProof.JSCert.Registered.CoerceFile.requests
