import JModelModuleGoalRead
import JModelModuleReuseRead
import JModelModuleReuseIssue
import JModelModuleReuseObserve
import JModelModuleReuse
import JModelModulePlanned
import JModelModuleOnceRead
import JModelModuleOnceCache
import JModelModuleOnceTurns
import JModelModuleOnceReactions
import JModelModuleOnceDone
import JModelModuleOnce
import JModelModuleMetaJobs
import JModelModuleMeta
import JModelModuleInvokeRead
import JModelModuleInvokeCall
import JModelModuleInvoke
import JModelModuleThisRequest
import JModelModuleThis
import JModelModuleDeferredThen
import JModelModuleDeferredLeaf
import JModelModuleDeferredReject
import JModelModuleNamespaceRead
import JModelModuleStreamGraph
import JModelModuleStreamIssue
import JModelModuleStreamBuffer
import JModelModuleStreamWatch
import JModelModuleStreamLoop
import JModelModuleStreamProduce
import JModelModuleStreamObserve
import JModelModuleStreams

#print axioms JsProof.JSCert.Registered.GoalRead.read_iff
#print axioms JsProof.JSCert.Registered.GoalRead.script_iff
#print axioms JsProof.JSCert.Registered.GoalRead.module_iff
#print axioms JsProof.JSCert.Registered.ReuseRead.script_iff
#print axioms JsProof.JSCert.Registered.ReuseRead.module_iff
#print axioms JsProof.JSCert.Registered.ReuseRead.cached_iff
#print axioms JsProof.JSCert.Registered.ReuseIssue.pair_iff
#print axioms JsProof.JSCert.Registered.ReuseIssue.fresh_pair
#print axioms JsProof.JSCert.Registered.ReuseIssue.sent_iff
#print axioms JsProof.JSCert.Registered.ReuseIssue.distinct_iff
#print axioms JsProof.JSCert.Registered.ReuseObserve.check_eq
#print axioms JsProof.JSCert.Registered.ReuseObserve.check_iff
#print axioms JsProof.JSCert.Registered.ReuseObserve.release_iff
#print axioms JsProof.JSCert.Registered.ReuseObserve.published_iff
#print axioms JsProof.JSCert.Registered.ReuseObserve.result
#print axioms JsProof.JSCert.Registered.ReuseFile.observe_iff
#print axioms JsProof.JSCert.Registered.ReuseFile.script
#print axioms JsProof.JSCert.Registered.ReuseFile.file
#print axioms JsProof.JSCert.Registered.ModulePlanned.executed_iff
#print axioms JsProof.JSCert.Registered.ModulePlanned.evaluated
#print axioms JsProof.JSCert.Registered.ModulePlanned.unique
#print axioms JsProof.JSCert.Registered.OnceRead.external_iff
#print axioms JsProof.JSCert.Registered.OnceRead.script_iff
#print axioms JsProof.JSCert.Registered.OnceRead.module_iff
#print axioms JsProof.JSCert.Registered.OnceRead.sources_iff
#print axioms JsProof.JSCert.Registered.OnceCache.one_iff
#print axioms JsProof.JSCert.Registered.OnceCache.append_iff
#print axioms JsProof.JSCert.Registered.OnceCache.deliver_iff
#print axioms JsProof.JSCert.Registered.OnceCache.unchanged
#print axioms JsProof.JSCert.Registered.OnceCache.eval_iff
#print axioms JsProof.JSCert.Registered.OnceCache.drain_iff
#print axioms JsProof.JSCert.Registered.OnceTurns.step_iff
#print axioms JsProof.JSCert.Registered.OnceTurns.between_iff
#print axioms JsProof.JSCert.Registered.OnceTurns.paired_iff
#print axioms JsProof.JSCert.Registered.OnceTurns.slots
#print axioms JsProof.JSCert.Registered.OnceReactions.adopted_iff
#print axioms JsProof.JSCert.Registered.OnceReactions.continued_iff
#print axioms JsProof.JSCert.Registered.OnceReactions.sequence_iff
#print axioms JsProof.JSCert.Registered.OnceReactions.unique
#print axioms JsProof.JSCert.Registered.OnceReactions.unobserved_failure
#print axioms JsProof.JSCert.Registered.OnceDone.assertion_iff
#print axioms JsProof.JSCert.Registered.OnceDone.lane_iff
#print axioms JsProof.JSCert.Registered.OnceDone.finished_iff
#print axioms JsProof.JSCert.Registered.OnceDone.served_iff
#print axioms JsProof.JSCert.Registered.OnceDone.complete
#print axioms JsProof.JSCert.Registered.OnceFile.body_iff
#print axioms JsProof.JSCert.Registered.OnceFile.run_iff
#print axioms JsProof.JSCert.Registered.OnceFile.script
#print axioms JsProof.JSCert.Registered.OnceFile.file
#print axioms JsProof.JSCert.Registered.OnceFile.observed
#print axioms JsProof.JSCert.Registered.MetaJobs.callback_iff
#print axioms JsProof.JSCert.Registered.MetaJobs.notify_iff
#print axioms JsProof.JSCert.Registered.MetaJobs.processed_iff
#print axioms JsProof.JSCert.Registered.MetaFile.executed_iff
#print axioms JsProof.JSCert.Registered.MetaFile.file
#print axioms JsProof.JSCert.Registered.MetaFile.binding
#print axioms JsProof.JSCert.Registered.MetaFile.recovery
#print axioms JsProof.JSCert.Registered.InvokeRead.statements_iff
#print axioms JsProof.JSCert.Registered.InvokeRead.source_iff
#print axioms JsProof.JSCert.Registered.InvokeCall.abrupt
#print axioms JsProof.JSCert.Registered.InvokeCall.one_eq
#print axioms JsProof.JSCert.Registered.InvokeCall.one_iff
#print axioms JsProof.JSCert.Registered.InvokeCall.series_eq
#print axioms JsProof.JSCert.Registered.InvokeCall.series_iff
#print axioms JsProof.JSCert.Registered.InvokeFile.processing
#print axioms JsProof.JSCert.Registered.InvokeFile.after
#print axioms JsProof.JSCert.Registered.InvokeFile.client_iff
#print axioms JsProof.JSCert.Registered.InvokeFile.file
#print axioms JsProof.JSCert.Registered.InvokeFile.every_order
#print axioms JsProof.JSCert.Registered.ThisRequest.bound
#print axioms JsProof.JSCert.Registered.ThisRequest.issued_iff
#print axioms JsProof.JSCert.Registered.ThisRequest.both
#print axioms JsProof.JSCert.Registered.ThisRequest.read_iff
#print axioms JsProof.JSCert.Registered.ThisRequest.agrees_iff
#print axioms JsProof.JSCert.Registered.ThisFile.notified_iff
#print axioms JsProof.JSCert.Registered.ThisFile.failed_notice
#print axioms JsProof.JSCert.Registered.ThisFile.load_iff
#print axioms JsProof.JSCert.Registered.ThisFile.client_iff
#print axioms JsProof.JSCert.Registered.ThisFile.file
#print axioms JsProof.JSCert.Registered.DeferredThen.ordinary
#print axioms JsProof.JSCert.Registered.DeferredThen.delivery_iff
#print axioms JsProof.JSCert.Registered.DeferredThen.unchanged
#print axioms JsProof.JSCert.Registered.DeferredLeaf.source_iff
#print axioms JsProof.JSCert.Registered.DeferredLeaf.target
#print axioms JsProof.JSCert.Registered.DeferredLeaf.delivers
#print axioms JsProof.JSCert.Registered.DeferredLeaf.client_iff
#print axioms JsProof.JSCert.Registered.DeferredLeaf.file
#print axioms JsProof.JSCert.Registered.DeferredReject.source_iff
#print axioms JsProof.JSCert.Registered.DeferredReject.failed_iff
#print axioms JsProof.JSCert.Registered.DeferredReject.file
#print axioms JsProof.JSCert.Registered.DeferredReject.settled
#print axioms JsProof.JSCert.Registered.NamespaceRead.passive_iff
#print axioms JsProof.JSCert.Registered.NamespaceRead.scalar_iff
#print axioms JsProof.JSCert.Registered.NamespaceRead.unique
#print axioms JsProof.JSCert.Registered.StreamGraph.failure_iff
#print axioms JsProof.JSCert.Registered.StreamGraph.exports_iff
#print axioms JsProof.JSCert.Registered.StreamGraph.supplied_iff
#print axioms JsProof.JSCert.Registered.StreamIssue.emit_eq
#print axioms JsProof.JSCert.Registered.StreamIssue.issued_iff
#print axioms JsProof.JSCert.Registered.StreamIssue.append
#print axioms JsProof.JSCert.Registered.StreamIssue.size
#print axioms JsProof.JSCert.Registered.StreamBuffer.submit_iff
#print axioms JsProof.JSCert.Registered.StreamBuffer.turn_iff
#print axioms JsProof.JSCert.Registered.StreamBuffer.series_iff
#print axioms JsProof.JSCert.Registered.StreamBuffer.drained
#print axioms JsProof.JSCert.Registered.StreamBuffer.next_done
#print axioms JsProof.JSCert.Registered.StreamWatch.atIndex_eq
#print axioms JsProof.JSCert.Registered.StreamWatch.readValue_eq
#print axioms JsProof.JSCert.Registered.StreamWatch.collect_eq
#print axioms JsProof.JSCert.Registered.StreamWatch.checked_iff
#print axioms JsProof.JSCert.Registered.StreamWatch.mismatch
#print axioms JsProof.JSCert.Registered.StreamLoop.iterate_eq
#print axioms JsProof.JSCert.Registered.StreamLoop.iterate_iff
#print axioms JsProof.JSCert.Registered.StreamLoop.stops_at
#print axioms JsProof.JSCert.Registered.StreamLoop.reported_iff
#print axioms JsProof.JSCert.Registered.StreamProduce.array_iff
#print axioms JsProof.JSCert.Registered.StreamProduce.drained
#print axioms JsProof.JSCert.Registered.StreamProduce.producer_iff
#print axioms JsProof.JSCert.Registered.StreamProduce.expectations
#print axioms JsProof.JSCert.Registered.StreamObserve.success
#print axioms JsProof.JSCert.Registered.StreamObserve.sequential
#print axioms JsProof.JSCert.Registered.StreamObserve.accepted_iff
#print axioms JsProof.JSCert.Registered.StreamObserve.clean_iff
#print axioms JsProof.JSCert.Registered.StreamObserve.profile_iff
#print axioms JsProof.JSCert.Registered.StreamObserve.bad_second
#print axioms JsProof.JSCert.Registered.StreamFile.evidence_iff
#print axioms JsProof.JSCert.Registered.StreamFile.file
#print axioms JsProof.JSCert.Registered.StreamFile.origin
#print axioms JsProof.JSCert.Registered.StreamFile.array_closed
#print axioms JsProof.JSCert.Registered.StreamFile.pair
#print axioms JsProof.JSCert.Registered.StreamFile.single
