import ValueTicketBudget

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace JsProof.Values.TicketCostTests

-- The private declaration has the largest structural bound, yet the
-- public declaration determines the shared budget after admission.
def src :=
  "function only(x){return x || !x;}\nexport function second(y){return y && false;}"

def spec := r#"{
  "schema":"js-lean.values/1","mode":"strict-module","module":"ticket.mjs",
  "functions":[
    {"name":"only","args":{"x":"boolean"},"pre":["truthy","$x"],"post":{"return":true}},
    {"name":"second","args":{"y":"boolean"},"pre":true,"post":{"return":false}}
  ]
}"#

def functions := (frontend "ticket.mjs" src spec).toOption.getD []
def tickets := functions.map ticket

theorem checked : FromSource "ticket.mjs" src spec tickets :=
  source_claims (binding (p := functions) (by rfl)) rfl

theorem counts : tickets.map Ticket.bound = [6,4] ∧
    tickets.map Ticket.budget = [3,4] ∧ Ticket.maximum tickets = 4 := by
  exact ⟨rfl, rfl, rfl⟩

theorem certificate : SourceBudget "ticket.mjs" src spec tickets :=
  checked.maximum (by decide)

theorem exhausted :
    ∃ f ∈ functions, ∃ x, Admits f x ∧ drive (concrete x) 3 (.visit f.body []) = none := by
  obtain ⟨p, h, _, _, runs⟩ := certificate
  have expected : Bound "ticket.mjs" src spec functions := binding (by rfl)
  cases expected.unique h
  exact (runs 3).2.mp (by rw [counts.2.2]; decide)

theorem budgets :
    ∀ t ∈ tickets, t.budget ≤ t.bound ∧ t.budget ≤ 4 := by
  intro t mem
  obtain ⟨_, _, h⟩ := (certify functions).tickets t mem
  exact ⟨h.ticket_le_bound, Ticket.maximum_le_iff.mp (Nat.le_of_eq counts.2.2) t mem⟩

end JsProof.Values.TicketCostTests

#print axioms JsProof.Values.Ticket.maximum
#print axioms JsProof.Values.Ticket.maximum_le_iff
#print axioms JsProof.Values.Checks.ticket_le_bound
#print axioms JsProof.Values.Checks.budget_iff
#print axioms JsProof.Values.Checks.budget_exhausted_iff
#print axioms JsProof.Values.Checks.budget_claim
#print axioms JsProof.Values.Inventory.maximum
#print axioms JsProof.Values.SourceBudget
#print axioms JsProof.Values.FromSource.maximum
#print axioms JsProof.Values.TicketCostTests.checked
#print axioms JsProof.Values.TicketCostTests.counts
#print axioms JsProof.Values.TicketCostTests.certificate
#print axioms JsProof.Values.TicketCostTests.exhausted
#print axioms JsProof.Values.TicketCostTests.budgets
