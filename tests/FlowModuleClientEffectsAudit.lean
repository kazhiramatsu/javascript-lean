import JModelModuleShadow
import JModelModuleChainJobs
import JModelModuleChain
import JModelModuleObjectHeap
import JModelModuleObject
import JModelModuleResourceQueue
import JModelModuleResourceScope
import JModelModuleResourceHooks
import JModelModuleResource

#print axioms JsProof.JSCert.Registered.ShadowImport.inspect_iff
#print axioms JsProof.JSCert.Registered.ShadowImport.guest_iff
#print axioms JsProof.JSCert.Registered.ShadowImport.converted_iff
#print axioms JsProof.JSCert.Registered.ShadowImport.crossed_iff
#print axioms JsProof.JSCert.Registered.ShadowImport.file
#print axioms JsProof.JSCert.Registered.ImportRequests.reserve_iff
#print axioms JsProof.JSCert.Registered.ImportRequests.delivery_iff
#print axioms JsProof.JSCert.Registered.ImportRequests.resolved_iff
#print axioms JsProof.JSCert.Registered.ImportRequests.attempted_iff
#print axioms JsProof.JSCert.Registered.ImportRequests.synchronous_iff
#print axioms JsProof.JSCert.Registered.ImportRequests.file
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.forward_effect
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.forward_iff
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.publish_effect
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.published
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.nested_effect
#print axioms JsProof.JSCert.Registered.ModuleObjectHeap.nested_iff
#print axioms JsProof.JSCert.Registered.ModuleObjects.covered
#print axioms JsProof.JSCert.Registered.ModuleObjects.read_iff
#print axioms JsProof.JSCert.Registered.ModuleObjects.self_iff
#print axioms JsProof.JSCert.Registered.ModuleObjects.observed_iff
#print axioms JsProof.JSCert.Registered.ModuleObjects.file
#print axioms JsProof.JSCert.Registered.ResourceQueue.update_iff
#print axioms JsProof.JSCert.Registered.ResourceQueue.register_iff
#print axioms JsProof.JSCert.Registered.ResourceQueue.drained_iff
#print axioms JsProof.JSCert.Registered.ResourceQueue.resumes_iff
#print axioms JsProof.JSCert.Registered.ResourceQueue.resume_count
#print axioms JsProof.JSCert.Registered.ResourceQueue.no_early_finish
#print axioms JsProof.JSCert.Registered.ResourceQueue.immediate_iff
#print axioms JsProof.JSCert.Registered.ResourceQueue.finished_iff
#print axioms JsProof.JSCert.Registered.ResourceScopes.choose_iff
#print axioms JsProof.JSCert.Registered.ResourceScopes.exited_iff
#print axioms JsProof.JSCert.Registered.ResourceScopes.nullish_iff
#print axioms JsProof.JSCert.Registered.ResourceScopes.block_iff
#print axioms JsProof.JSCert.Registered.ResourceScopes.evaluated_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.access_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.setup_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.assignment_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.read_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.dispose_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.finish_iff
#print axioms JsProof.JSCert.Registered.ResourceHooks.counts
#print axioms JsProof.JSCert.Registered.ResourceHooks.checked_iff
#print axioms JsProof.JSCert.Registered.ResourceFiles.file
