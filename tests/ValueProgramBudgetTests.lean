import ValueProgramBudget

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace JsProof.Values.ProgramCostTests

def src :=
  "function headOrTrue(s){return s.length ? s[0] : !s;}\nexport function id(x){return x;}"

def spec := r#"{
  "schema":"js-lean.values/1","mode":"strict-module","module":"budget.mjs",
  "functions":[
    {"name":"id","args":{"x":"primitive"},"pre":true,"post":{"return":"$x"}},
    {"name":"headOrTrue","args":{"s":"string"},"pre":true,
      "post":{"return":["if",["truthy","$s"],["unit","$s","0"],true]}}
  ]
}"#

def helper : Function where
  name := "headOrTrue"
  exported := false
  offset := 0
  param := "s"
  body := .cond (.leaf (.length false)) (.leaf (.unit false 0)) (.neg (.leaf .input))
  domain := { base := .string }
  pre := .const true
  post := .choose .truth (.unit 0) (.lit (.flag true))

def exported : Function where
  name := "id"
  exported := true
  offset := 53
  param := "x"
  body := .leaf .input
  domain := { base := .primitive, nullable := true }
  pre := .const true
  post := .arg

def functions : Program := [helper, exported]

theorem linked : Bound "budget.mjs" src spec functions := binding (by rfl)

theorem counts :
    functions.budget = 6 ∧ exported.budget = 1 ∧
    (functions.map ticket).map Ticket.bound = [7,1] := by decide +kernel

theorem shorter_fails :
    ∃ f ∈ functions, ∃ x, Admits f x ∧ drive (concrete x) 5 (.visit f.body []) = none :=
  (linked.budget_exhausted_iff (by decide)).mp (by rw [counts.1]; decide)

theorem private_witness :
    helper ∈ functions ∧ Admits helper (.text []) ∧
    drive (concrete (.text [])) 5 (.visit helper.body []) = none :=
  ⟨.head _, (admits_check _ _).mp rfl, rfl⟩

theorem verified : Verified "budget.mjs" src spec :=
  ⟨functions, linked, (certify functions).success (by rfl)⟩

theorem all_invocations :
    ∀ f ∈ functions, (∃ x, Admits f x) ∧ ∀ x, Admits f x →
      drive (concrete x) 6 (.visit f.body []) = some (f.post.result x) :=
  (linked.budget_valid_iff (by decide)).mp ⟨verified, Nat.le_of_eq counts.1⟩

theorem every_ticket :
    ∀ t ∈ functions.map ticket, ∃ f ∈ functions, ReplayBudget f t 6 := by
  rw [← counts.1]
  exact ((certify functions).budgets linked (by decide)).2

end JsProof.Values.ProgramCostTests

#print axioms JsProof.Values.Program.budget
#print axioms JsProof.Values.Program.budget_le_iff
#print axioms JsProof.Values.Program.budget_attained
#print axioms JsProof.Values.Bound.budget_iff
#print axioms JsProof.Values.Bound.budget_attained
#print axioms JsProof.Values.Bound.budget_exhausted_iff
#print axioms JsProof.Values.Bound.budget_valid_iff
#print axioms JsProof.Values.Checks.budget_le
#print axioms JsProof.Values.ReplayBudget
#print axioms JsProof.Values.Inventory.budgets
#print axioms JsProof.Values.FromSource.budget
#print axioms JsProof.Values.ProgramCostTests.linked
#print axioms JsProof.Values.ProgramCostTests.counts
#print axioms JsProof.Values.ProgramCostTests.shorter_fails
#print axioms JsProof.Values.ProgramCostTests.private_witness
#print axioms JsProof.Values.ProgramCostTests.verified
#print axioms JsProof.Values.ProgramCostTests.all_invocations
#print axioms JsProof.Values.ProgramCostTests.every_ticket
