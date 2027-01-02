import JModelAsyncWaitReports
import JModelAsyncWaitSend
import JModelAsyncWaitBatch
import JModelAsyncWaitFast
import JModelAsyncWaitTimer
import JModelAsyncWaitTimeout
import JModelAsyncWaitExpiry

#print axioms JsProof.JSCert.Registered.AsyncWaitReports.reports_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitReports.delivered
#print axioms JsProof.JSCert.Registered.AsyncWaitReports.extend
#print axioms JsProof.JSCert.Registered.AsyncWaitSend.projected
#print axioms JsProof.JSCert.Registered.AsyncWaitSend.before_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitSend.publishing
#print axioms JsProof.JSCert.Registered.AsyncWaitSend.send_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitSend.finished
#print axioms JsProof.JSCert.Registered.AsyncWaitBatch.prepare_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitBatch.origin
#print axioms JsProof.JSCert.Registered.AsyncWaitFast.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitFast.observed
#print axioms JsProof.JSCert.Registered.AsyncWaitFast.file
#print axioms JsProof.JSCert.Registered.AsyncWaitFast.spawned
#print axioms JsProof.JSCert.Registered.AsyncWaitTimer.pending
#print axioms JsProof.JSCert.Registered.AsyncWaitTimer.run
#print axioms JsProof.JSCert.Registered.AsyncWaitTimer.wait_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitTimer.cannot_steal
#print axioms JsProof.JSCert.Registered.AsyncWaitTimeout.projected
#print axioms JsProof.JSCert.Registered.AsyncWaitTimeout.calls_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitTimeout.trace_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitTimeout.completed
#print axioms JsProof.JSCert.Registered.AsyncWaitTimeout.post
#print axioms JsProof.JSCert.Registered.AsyncWaitExpiry.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExpiry.transport
#print axioms JsProof.JSCert.Registered.AsyncWaitExpiry.observed
#print axioms JsProof.JSCert.Registered.AsyncWaitExpiry.file
#print axioms JsProof.JSCert.Registered.AsyncWaitExpiry.spawned
