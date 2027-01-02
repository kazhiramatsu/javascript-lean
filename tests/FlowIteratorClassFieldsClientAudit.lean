import JModelIteratorClassFieldRead
import JModelIteratorClassFieldClose
import JModelIteratorClassFieldDeclare
import JModelIteratorClassFieldAllocate
import JModelIteratorClassFieldPrepare
import JModelIteratorClassFieldRun
import JModelIteratorClassFieldFile
import JModelIteratorClassFieldMethod
import JModelIteratorDenseWalk
import JModelIteratorDenseLiteral
import JModelIteratorDenseArray
import JModelIteratorDenseMethods
import JModelIteratorDenseArguments
import JModelIteratorDenseDomain
import JModelIteratorTrialWrite
import JModelIteratorTrialHooks
import JModelIteratorTrialSetup
import JModelIteratorTrialBody
import JModelIteratorTrialRun
import JModelIteratorTrialLoop
import JModelIteratorTrialWitness
import JModelIteratorTrialFile

#print axioms JsProof.JSCert.Registered.IteratorClassFields.static_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.read_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.inspect_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.allocated
#print axioms JsProof.JSCert.Registered.IteratorClassFields.not_same
#print axioms JsProof.JSCert.Registered.IteratorClassFields.raised
#print axioms JsProof.JSCert.Registered.IteratorClassFields.next_value
#print axioms JsProof.JSCert.Registered.IteratorClassFields.returned
#print axioms JsProof.JSCert.Registered.IteratorClassFields.eager
#print axioms JsProof.JSCert.Registered.IteratorClassFields.declare_eq
#print axioms JsProof.JSCert.Registered.IteratorClassFields.declared
#print axioms JsProof.JSCert.Registered.IteratorClassFields.initialize_eq
#print axioms JsProof.JSCert.Registered.IteratorClassFields.initialized
#print axioms JsProof.JSCert.Registered.IteratorClassFields.instance_eq
#print axioms JsProof.JSCert.Registered.IteratorClassFields.instance_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.fresh_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.create_eq
#print axioms JsProof.JSCert.Registered.IteratorClassFields.create_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.prepared_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.boundary_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.preserve
#print axioms JsProof.JSCert.Registered.IteratorClassFields.field_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.exception_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.run_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.complete_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.file
#print axioms JsProof.JSCert.Registered.IteratorClassFields.intrinsic
#print axioms JsProof.JSCert.Registered.IteratorClassFields.begin_iff
#print axioms JsProof.JSCert.Registered.IteratorClassFields.ask_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.stop_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.cut
#print axioms JsProof.JSCert.Registered.IteratorDense.walk_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.slots
#print axioms JsProof.JSCert.Registered.IteratorDense.fresh
#print axioms JsProof.JSCert.Registered.IteratorDense.exact_values
#print axioms JsProof.JSCert.Registered.IteratorDense.executable
#print axioms JsProof.JSCert.Registered.IteratorDense.select_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.select_checked
#print axioms JsProof.JSCert.Registered.IteratorDense.installed
#print axioms JsProof.JSCert.Registered.IteratorDense.install_checked
#print axioms JsProof.JSCert.Registered.IteratorDense.ordered
#print axioms JsProof.JSCert.Registered.IteratorDense.methods_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.methods_checked
#print axioms JsProof.JSCert.Registered.IteratorDense.value_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.entries_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.enumerate_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.enumerate_checked
#print axioms JsProof.JSCert.Registered.IteratorDense.domain_iff
#print axioms JsProof.JSCert.Registered.IteratorDense.domain_checked
#print axioms JsProof.JSCert.Registered.IteratorTrial.data_length
#print axioms JsProof.JSCert.Registered.IteratorTrial.setter_stuck
#print axioms JsProof.JSCert.Registered.IteratorTrial.write_length
#print axioms JsProof.JSCert.Registered.IteratorTrial.field_length
#print axioms JsProof.JSCert.Registered.IteratorTrial.returned
#print axioms JsProof.JSCert.Registered.IteratorTrial.thrown
#print axioms JsProof.JSCert.Registered.IteratorTrial.abrupt
#print axioms JsProof.JSCert.Registered.IteratorTrial.next
#print axioms JsProof.JSCert.Registered.IteratorTrial.plain
#print axioms JsProof.JSCert.Registered.IteratorTrial.error
#print axioms JsProof.JSCert.Registered.IteratorTrial.setup_eq
#print axioms JsProof.JSCert.Registered.IteratorTrial.ready_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.receiver_eq
#print axioms JsProof.JSCert.Registered.IteratorTrial.received_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.provision
#print axioms JsProof.JSCert.Registered.IteratorTrial.test_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.run_eq
#print axioms JsProof.JSCert.Registered.IteratorTrial.observed_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.all_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.project
#print axioms JsProof.JSCert.Registered.IteratorTrial.steps_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.schedule_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.append
#print axioms JsProof.JSCert.Registered.IteratorTrial.project_all
#print axioms JsProof.JSCert.Registered.IteratorTrial.original_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.file
#print axioms JsProof.JSCert.Registered.IteratorTrial.Example.loose
#print axioms JsProof.JSCert.Registered.IteratorTrial.Example.exact_state
#print axioms JsProof.JSCert.Registered.IteratorTrial.Example.conflict
#print axioms JsProof.JSCert.Registered.IteratorTrial.check_iff
#print axioms JsProof.JSCert.Registered.IteratorTrial.conservative
#print axioms JsProof.JSCert.Registered.IteratorTrial.exact_pass
#print axioms JsProof.JSCert.Registered.IteratorTrial.replay
