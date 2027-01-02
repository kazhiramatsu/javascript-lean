import JModelAsyncWaitPending
import JModelAsyncWaitEnroll
import JModelAsyncWaitWake
import JModelAsyncWaitExposed
import JModelAsyncWaitResolve
import JModelAsyncWaitDelivery
import JModelAsyncWaitNotify
import JModelAsyncWaitSchedule
import JModelAsyncWaitLaunch
import JModelAsyncWaitDeadline
import JModelAsyncWaitCount
import JModelAsyncWaitVacant
import JModelAsyncWaitNotifyEmpty
import JModelAsyncWaitOrigin
import JModelAsyncWaitMail
import JModelAsyncWaitExchange
import JModelAsyncWaitCatch
import JModelAsyncWaitCell
import JModelAsyncWaitData
import JModelAsyncWaitWorker
import JModelAsyncWaitSession
import JModelAsyncWaitAgent
import JModelAsyncWaitMessages

#print axioms JsProof.JSCert.Registered.AsyncWaitPending.suspend_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitPending.pending_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitPending.exclusive
#print axioms JsProof.JSCert.Registered.AsyncWaitEnroll.step_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitEnroll.created
#print axioms JsProof.JSCert.Registered.AsyncWaitEnroll.listen_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitEnroll.all_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitEnroll.armed_state
#print axioms JsProof.JSCert.Registered.AsyncWaitWake.dispatch_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitWake.selected
#print axioms JsProof.JSCert.Registered.AsyncWaitWake.enrolled
#print axioms JsProof.JSCert.Registered.AsyncWaitWake.all_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitWake.released
#print axioms JsProof.JSCert.Registered.AsyncWaitExposed.fresh_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExposed.build_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExposed.installed
#print axioms JsProof.JSCert.Registered.AsyncWaitExposed.addresses
#print axioms JsProof.JSCert.Registered.AsyncWaitResolve.route_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitResolve.inspect_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDelivery.collect_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDelivery.direct_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDelivery.many_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDelivery.resume_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitNotify.provenance
#print axioms JsProof.JSCert.Registered.AsyncWaitNotify.snapshot
#print axioms JsProof.JSCert.Registered.AsyncWaitNotify.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitNotify.file
#print axioms JsProof.JSCert.Registered.AsyncWaitSchedule.signal_eq
#print axioms JsProof.JSCert.Registered.AsyncWaitSchedule.check_eq
#print axioms JsProof.JSCert.Registered.AsyncWaitSchedule.step
#print axioms JsProof.JSCert.Registered.AsyncWaitSchedule.script_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitSchedule.silent
#print axioms JsProof.JSCert.Registered.AsyncWaitLaunch.limits_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitLaunch.started_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDeadline.trace
#print axioms JsProof.JSCert.Registered.AsyncWaitDeadline.reordered
#print axioms JsProof.JSCert.Registered.AsyncWaitDeadline.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitDeadline.file
#print axioms JsProof.JSCert.Registered.AsyncWaitCount.location
#print axioms JsProof.JSCert.Registered.AsyncWaitCount.primitive_eq
#print axioms JsProof.JSCert.Registered.AsyncWaitCount.conversion
#print axioms JsProof.JSCert.Registered.AsyncWaitCount.argument_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitCount.fallback_log
#print axioms JsProof.JSCert.Registered.AsyncWaitVacant.probe_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitVacant.loop_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitVacant.checks
#print axioms JsProof.JSCert.Registered.AsyncWaitVacant.retained
#print axioms JsProof.JSCert.Registered.AsyncWaitVacant.frame
#print axioms JsProof.JSCert.Registered.AsyncWaitNotifyEmpty.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitNotifyEmpty.file
#print axioms JsProof.JSCert.Registered.AsyncWaitOrigin.vacant
#print axioms JsProof.JSCert.Registered.AsyncWaitOrigin.order
#print axioms JsProof.JSCert.Registered.AsyncWaitOrigin.boundary
#print axioms JsProof.JSCert.Registered.AsyncWaitOrigin.notify
#print axioms JsProof.JSCert.Registered.AsyncWaitOrigin.deadline
#print axioms JsProof.JSCert.Registered.AsyncWaitMail.ready
#print axioms JsProof.JSCert.Registered.AsyncWaitMail.step_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitMail.walk_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.finish_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.received
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.extend
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.complete_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.ending_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitExchange.notice
#print axioms JsProof.JSCert.Registered.AsyncWaitCatch.caught_eq
#print axioms JsProof.JSCert.Registered.AsyncWaitCatch.mapped
#print axioms JsProof.JSCert.Registered.AsyncWaitCatch.caught_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitCatch.effects
#print axioms JsProof.JSCert.Registered.AsyncWaitCell.call_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitCell.exec_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitCell.recovered
#print axioms JsProof.JSCert.Registered.AsyncWaitData.unique
#print axioms JsProof.JSCert.Registered.AsyncWaitData.inspected_word
#print axioms JsProof.JSCert.Registered.AsyncWaitData.stored
#print axioms JsProof.JSCert.Registered.AsyncWaitData.decimal
#print axioms JsProof.JSCert.Registered.AsyncWaitWorker.work_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitWorker.serial
#print axioms JsProof.JSCert.Registered.AsyncWaitSession.seen_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitSession.resume
#print axioms JsProof.JSCert.Registered.AsyncWaitSession.joined
#print axioms JsProof.JSCert.Registered.AsyncWaitAgent.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitAgent.file
#print axioms JsProof.JSCert.Registered.AsyncWaitAgent.spawned
#print axioms JsProof.JSCert.Registered.AsyncWaitMessages.result_iff
#print axioms JsProof.JSCert.Registered.AsyncWaitMessages.observed
#print axioms JsProof.JSCert.Registered.AsyncWaitMessages.file
#print axioms JsProof.JSCert.Registered.AsyncWaitMessages.spawned
