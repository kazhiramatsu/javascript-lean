import Test262TlaPass
import Test262TlaLaws

#print axioms JsProof.Test262.ModuleAwait.resolve_promise
#print axioms JsProof.Test262.ModuleAwait.issued_settled
#print axioms JsProof.Test262.ModuleAwait.issued_lookup
#print axioms JsProof.Test262.ModuleAwait.suspend_native
#print axioms JsProof.Test262.ModuleAwait.resume_exact
#print axioms JsProof.Test262.ModuleAwait.pending_cannot_resume

#print axioms JsProof.Test262.ModuleAwait.resumed
#print axioms JsProof.Test262.ModuleAwait.settled_message
#print axioms JsProof.Test262.ModuleAwait.Completed.clean
#print axioms JsProof.Test262.ModuleAwait.completed

#print axioms JsProof.Test262.ModuleAwait.Success.finished
#print axioms JsProof.Test262.ModuleAwait.success
#print axioms JsProof.Test262.ModuleAwait.pass

#print axioms JsProof.Test262.ModuleAwait.parked
#print axioms JsProof.Test262.ModuleAwait.reaction
#print axioms JsProof.Test262.ModuleAwait.resumes
#print axioms JsProof.Test262.ModuleAwait.Resumes.exact_count
#print axioms JsProof.Test262.ModuleAwait.awaited
#print axioms JsProof.Test262.ModuleAwait.throw_stops
#print axioms JsProof.Test262.ModuleAwait.branch_chosen
#print axioms JsProof.Test262.ModuleAwait.finally_keeps
#print axioms JsProof.Test262.ModuleAwait.finally_overrides
#print axioms JsProof.Test262.ModuleAwait.never_update
#print axioms JsProof.Test262.ModuleAwait.first_key
#print axioms JsProof.Test262.ModuleAwait.first_value
#print axioms JsProof.Test262.ModuleAwait.tdz
#print axioms JsProof.Test262.ModuleAwait.restored
