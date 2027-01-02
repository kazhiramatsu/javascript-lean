import JModelAsyncDriver
import JModelAsyncArgumentWrites
import JModelAsyncActivation
import JModelAsyncActivationFile
import JModelAsyncForAwait
import JModelAsyncYield
import JModelAsyncYieldIdentifier
import JModelAsyncBatch
import JModelAsyncTicks
import JModelAsyncForYield
import JModelAsyncCloseStart
import JModelAsyncClose

#print axioms JsProof.JSCert.Registered.AsyncDriver.framed
#print axioms JsProof.JSCert.Registered.AsyncDriver.path_iff
#print axioms JsProof.JSCert.Registered.AsyncDriver.replace
#print axioms JsProof.JSCert.Registered.AsyncDriver.executes_iff
#print axioms JsProof.JSCert.Registered.AsyncDriver.effects
#print axioms JsProof.JSCert.Registered.Activation.state
#print axioms JsProof.JSCert.Registered.Activation.update
#print axioms JsProof.JSCert.Registered.Activation.writes_iff
#print axioms JsProof.JSCert.Registered.Activation.stopped
#print axioms JsProof.JSCert.Registered.Activation.entry
#print axioms JsProof.JSCert.Registered.Activation.preBody
#print axioms JsProof.JSCert.Registered.Activation.prefix_iff
#print axioms JsProof.JSCert.Registered.Activation.outcome
#print axioms JsProof.JSCert.Registered.Activation.unhandled
#print axioms JsProof.JSCert.Registered.Activation.executes_iff
#print axioms JsProof.JSCert.Registered.Activation.arguments
#print axioms JsProof.JSCert.Registered.Activation.verified
#print axioms JsProof.JSCert.Registered.Activation.file
#print axioms JsProof.JSCert.Registered.ForAwaitClients.head
#print axioms JsProof.JSCert.Registered.ForAwaitClients.absent
#print axioms JsProof.JSCert.Registered.YieldClients.ticks
#print axioms JsProof.JSCert.Registered.YieldClients.method
#print axioms JsProof.JSCert.Registered.YieldClients.requests
#print axioms JsProof.JSCert.Registered.YieldName.request_iff
#print axioms JsProof.JSCert.Registered.YieldName.run_iff
#print axioms JsProof.JSCert.Registered.YieldName.append
#print axioms JsProof.JSCert.Registered.YieldName.immediate_iff
#print axioms JsProof.JSCert.Registered.YieldName.asynchronous_iff
#print axioms JsProof.JSCert.Registered.YieldName.file
#print axioms JsProof.JSCert.Registered.AsyncBatch.issue_iff
#print axioms JsProof.JSCert.Registered.AsyncBatch.append
#print axioms JsProof.JSCert.Registered.AsyncBatch.install_eq
#print axioms JsProof.JSCert.Registered.AsyncBatch.commit_eq
#print axioms JsProof.JSCert.Registered.AsyncBatch.path_iff
#print axioms JsProof.JSCert.Registered.AsyncBatch.overwrite
#print axioms JsProof.JSCert.Registered.TickClient.folded
#print axioms JsProof.JSCert.Registered.TickClient.launch
#print axioms JsProof.JSCert.Registered.TickClient.reacted
#print axioms JsProof.JSCert.Registered.TickClient.run_iff
#print axioms JsProof.JSCert.Registered.TickClient.effects
#print axioms JsProof.JSCert.Registered.TickClient.file
#print axioms JsProof.JSCert.Registered.ForYieldClient.folded
#print axioms JsProof.JSCert.Registered.ForYieldClient.launch
#print axioms JsProof.JSCert.Registered.ForYieldClient.reacted
#print axioms JsProof.JSCert.Registered.ForYieldClient.run_iff
#print axioms JsProof.JSCert.Registered.ForYieldClient.effects
#print axioms JsProof.JSCert.Registered.ForYieldClient.file
#print axioms JsProof.JSCert.Registered.CloseClient.launch
#print axioms JsProof.JSCert.Registered.CloseClient.modify_effect
#print axioms JsProof.JSCert.Registered.CloseClient.body_effect
#print axioms JsProof.JSCert.Registered.CloseClient.reacted
#print axioms JsProof.JSCert.Registered.CloseClient.run_iff
#print axioms JsProof.JSCert.Registered.CloseClient.pending
#print axioms JsProof.JSCert.Registered.CloseClient.throw_wins
#print axioms JsProof.JSCert.Registered.CloseClient.file
