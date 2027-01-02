import JModelArrayIndexVM
import JModelArrayIndexLayout
import JModelArrayIndexProperties
import JModelArrayIndexObserve
import JModelArrayIndexSetter
import JModelArrayIndexRestore
import JModelArrayIndexProbe
import JModelArrayLockVM
import JModelArrayLockReport
import JModelArrayLockVisit
import JModelArrayLockFile
import JModelArrayShortenMove
import JModelArrayShortenSchedule
import JModelArrayShortenFile
import JModelArrayOfVM
import JModelArrayOfPrefix
import JModelArrayOfConstruct
import JModelArrayOfMethods
import JModelArrayOfObserve
import JModelArrayOfRun
import JModelArrayOfFile

#print axioms JsProof.JSCert.Registered.ArrayIndexVM.source_iff
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.installed_iff
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.final
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.unique
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.write_iff
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.erase_effect
#print axioms JsProof.JSCert.Registered.ArrayIndexVM.erase_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.setup_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.setup_unique
#print axioms JsProof.JSCert.Registered.IndexLayout.query_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.enumerated_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.membership
#print axioms JsProof.JSCert.Registered.IndexLayout.own_visible
#print axioms JsProof.JSCert.Registered.IndexLayout.clean_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.clean_frame
#print axioms JsProof.JSCert.Registered.IndexLayout.parent_source
#print axioms JsProof.JSCert.Registered.IndexLayout.own_source
#print axioms JsProof.JSCert.Registered.IndexLayout.empty_index
#print axioms JsProof.JSCert.Registered.IndexLayout.descriptors
#print axioms JsProof.JSCert.Registered.IndexLayout.hidden_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.hidden_index
#print axioms JsProof.JSCert.Registered.IndexLayout.hidden_file
#print axioms JsProof.JSCert.Registered.IndexLayout.shadow_iff
#print axioms JsProof.JSCert.Registered.IndexLayout.data
#print axioms JsProof.JSCert.Registered.IndexLayout.isolated
#print axioms JsProof.JSCert.Registered.IndexLayout.prototype_file
#print axioms JsProof.JSCert.Registered.IndexSetter.installed
#print axioms JsProof.JSCert.Registered.IndexSetter.dispatch
#print axioms JsProof.JSCert.Registered.IndexSetter.backing
#print axioms JsProof.JSCert.Registered.IndexSetter.ordinary
#print axioms JsProof.JSCert.Registered.IndexSetter.changed
#print axioms JsProof.JSCert.Registered.IndexSetter.Changed.effect
#print axioms JsProof.JSCert.Registered.IndexSetter.Changed.getter
#print axioms JsProof.JSCert.Registered.IndexSetter.patch_patch
#print axioms JsProof.JSCert.Registered.IndexSetter.overwrite
#print axioms JsProof.JSCert.Registered.IndexSetter.again
#print axioms JsProof.JSCert.Registered.IndexSetter.restored
#print axioms JsProof.JSCert.Registered.IndexSetter.trial_iff
#print axioms JsProof.JSCert.Registered.IndexSetter.observed_iff
#print axioms JsProof.JSCert.Registered.IndexSetter.checked_iff
#print axioms JsProof.JSCert.Registered.IndexSetter.history
#print axioms JsProof.JSCert.Registered.IndexSetter.file
#print axioms JsProof.JSCert.Registered.ArrayLockVM.prevent_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.assign_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.define_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.blocked_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.report_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.Report.converted
#print axioms JsProof.JSCert.Registered.ArrayLockVM.Report.outcomes
#print axioms JsProof.JSCert.Registered.ArrayLockVM.visits_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.split_events
#print axioms JsProof.JSCert.Registered.ArrayLockVM.Visits.site
#print axioms JsProof.JSCert.Registered.ArrayLockVM.built_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.method_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.checked_iff
#print axioms JsProof.JSCert.Registered.ArrayLockVM.indices
#print axioms JsProof.JSCert.Registered.ArrayLockVM.definitions
#print axioms JsProof.JSCert.Registered.ArrayLockVM.file
#print axioms JsProof.JSCert.Registered.ShortenMove.hole
#print axioms JsProof.JSCert.Registered.ShortenMove.present
#print axioms JsProof.JSCert.Registered.ShortenMove.probe
#print axioms JsProof.JSCert.Registered.ShortenMove.live
#print axioms JsProof.JSCert.Registered.ShortenMove.result_append
#print axioms JsProof.JSCert.Registered.ShortenMove.small
#print axioms JsProof.JSCert.Registered.ShortenMove.inside
#print axioms JsProof.JSCert.Registered.ShortenMove.execute
#print axioms JsProof.JSCert.Registered.ShortenMove.segments
#print axioms JsProof.JSCert.Registered.ShortenMove.run
#print axioms JsProof.JSCert.Registered.ShortenMove.converts_iff
#print axioms JsProof.JSCert.Registered.ShortenMove.truncation
#print axioms JsProof.JSCert.Registered.ShortenMove.complete
#print axioms JsProof.JSCert.Registered.ShortenMove.trial_iff
#print axioms JsProof.JSCert.Registered.ShortenMove.budget
#print axioms JsProof.JSCert.Registered.ShortenMove.checked_iff
#print axioms JsProof.JSCert.Registered.ShortenMove.file
#print axioms JsProof.JSCert.Registered.ArrayOfVM.packed
#print axioms JsProof.JSCert.Registered.ArrayOfVM.gate_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.gate_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.write_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.invoke_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.run_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.installed_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.append
#print axioms JsProof.JSCert.Registered.ArrayOfVM.completed_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.failed
#print axioms JsProof.JSCert.Registered.ArrayOfVM.field_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.body_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.user_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.construct_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.proxy_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.models
#print axioms JsProof.JSCert.Registered.ArrayOfVM.trapped
#print axioms JsProof.JSCert.Registered.ArrayOfVM.poisonAt_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.guard_store
#print axioms JsProof.JSCert.Registered.ArrayOfVM.prepare_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.values_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.verify_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.inspect_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.respond_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.call_effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.effect
#print axioms JsProof.JSCert.Registered.ArrayOfVM.ran_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.observed_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.trial_iff
#print axioms JsProof.JSCert.Registered.ArrayOfVM.cons
#print axioms JsProof.JSCert.Registered.ArrayOfVM.split
#print axioms JsProof.JSCert.Registered.ArrayOfVM.writes
#print axioms JsProof.JSCert.Registered.ArrayOfVM.interrupted
#print axioms JsProof.JSCert.Registered.ArrayOfVM.TrialRun.values
#print axioms JsProof.JSCert.Registered.ArrayOfVM.TrialRun.descriptor
#print axioms JsProof.JSCert.Registered.ArrayOfVM.TrialRun.caught
#print axioms JsProof.JSCert.Registered.ArrayOfVM.TrialRun.proxy_throw
#print axioms JsProof.JSCert.Registered.ArrayOfVM.file
