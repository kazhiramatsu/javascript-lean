import JModelModuleFrontier
import JModelModuleCoordinationQueue
import JModelModuleCoordinationValue
import JModelModuleCoordination
import JModelModuleComponentTurns
import JModelModuleComponentResult
import JModelModuleComponent
import JModelModuleDeliveryJoin
import JModelModuleDeliveryQueue
import JModelModuleDeliveryWalk
import JModelModuleDeferredDelivery

#print axioms JsProof.JSCert.Registered.Frontier.effect_eq
#print axioms JsProof.JSCert.Registered.Frontier.complete_iff
#print axioms JsProof.JSCert.Registered.Frontier.collected_iff
#print axioms JsProof.JSCert.Registered.Frontier.unique
#print axioms JsProof.JSCert.Registered.Frontier.blocked_iff
#print axioms JsProof.JSCert.Registered.CoordinationQueue.resume_eq
#print axioms JsProof.JSCert.Registered.CoordinationQueue.turn_iff
#print axioms JsProof.JSCert.Registered.CoordinationQueue.schedule_iff
#print axioms JsProof.JSCert.Registered.CoordinationQueue.append_iff
#print axioms JsProof.JSCert.Registered.CoordinationQueue.observations
#print axioms JsProof.JSCert.Registered.CoordinationValue.primed_iff
#print axioms JsProof.JSCert.Registered.CoordinationValue.reads_iff
#print axioms JsProof.JSCert.Registered.CoordinationValue.published_iff
#print axioms JsProof.JSCert.Registered.CoordinationFile.sources_iff
#print axioms JsProof.JSCert.Registered.CoordinationFile.file
#print axioms JsProof.JSCert.Registered.ComponentTurns.move_iff
#print axioms JsProof.JSCert.Registered.ComponentTurns.reactions_iff
#print axioms JsProof.JSCert.Registered.ComponentTurns.settled
#print axioms JsProof.JSCert.Registered.ComponentTurns.visit_iff
#print axioms JsProof.JSCert.Registered.ComponentTurns.completed_iff
#print axioms JsProof.JSCert.Registered.ComponentResult.owner_iff
#print axioms JsProof.JSCert.Registered.ComponentResult.required
#print axioms JsProof.JSCert.Registered.ComponentResult.once
#print axioms JsProof.JSCert.Registered.ComponentResult.orders_iff
#print axioms JsProof.JSCert.Registered.ComponentResult.expected_iff
#print axioms JsProof.JSCert.Registered.ComponentFile.sources_iff
#print axioms JsProof.JSCert.Registered.ComponentFile.file
#print axioms JsProof.JSCert.Registered.DeliveryJoin.publish_iff
#print axioms JsProof.JSCert.Registered.DeliveryJoin.join_iff
#print axioms JsProof.JSCert.Registered.DeliveryQueue.schedule_iff
#print axioms JsProof.JSCert.Registered.DeliveryQueue.report_iff
#print axioms JsProof.JSCert.Registered.DeliveryQueue.chained_iff
#print axioms JsProof.JSCert.Registered.DeliveryQueue.intercepted
#print axioms JsProof.JSCert.Registered.DeliveryWalk.kept_iff
#print axioms JsProof.JSCert.Registered.DeliveryWalk.prepared_iff
#print axioms JsProof.JSCert.Registered.DeliveryWalk.access_iff
#print axioms JsProof.JSCert.Registered.DeliveryWalk.results_iff
#print axioms JsProof.JSCert.Registered.DeferredDeliveryFile.members_iff
#print axioms JsProof.JSCert.Registered.DeferredDeliveryFile.sources_iff
#print axioms JsProof.JSCert.Registered.DeferredDeliveryFile.file
