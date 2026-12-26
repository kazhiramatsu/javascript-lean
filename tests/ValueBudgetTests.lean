import ValueBudgetClaim

set_option backward.match.sparseCases false
namespace JsProof.Values.CostTests

-- x.length ? x[0] : !x
def branch : Tree Atom :=
  .cond (.leaf (.length false)) (.leaf (.unit false 0)) (.neg (.leaf .input))

def textBranch (pre : Guard) : Function where
  name := "headOrTrue"
  exported := true
  offset := 0
  param := "x"
  body := branch
  domain := { base := .string }
  pre := pre
  post := .choose .truth (.unit 0) (.lit (.flag true))

theorem estimate : branch.bound = 7 ∧ (textBranch (.const true)).budget = 6 ∧
    (textBranch .truth).budget = 4 ∧ (textBranch (.const false)).budget = 0 := by
  decide +kernel

theorem abrupt :
    drive (concrete .null) 2 (.visit branch []) = none ∧
    drive (concrete .null) 3 (.visit branch []) = some .typeError ∧
    drive (concrete (.big 1)) 3 (.visit branch []) = some (.prototype .length) := by
  decide +kernel

theorem empty_string :
    drive (concrete (.text [])) 5 (.visit branch []) = none ∧
    drive (concrete (.text [])) 6 (.visit branch []) = some (.ret (.flag true) true false) := by
  decide +kernel

theorem one_unit (s : Text) :
    drive (concrete (.text (0xd83d :: 0xde00 :: s))) 4 (.visit branch []) =
      some (.ret (.text [0xd83d]) true false) := by
  apply (drive_symbolic_iff _ (show branch.all Atom.supported = true from rfl)).mpr
  rw [Datum.shape]
  generalize eq : width (0xd83d :: 0xde00 :: s).length = n
  have pos : 0 < n := by rw [← eq]; exact (width_lt (by decide : 0 < 8) _).mpr (Nat.succ_pos _)
  simp only [branch, Interpreter.cost_cond, Interpreter.eval, symbolic, Shape.read,
    decide_eq_true pos, Output.test, ite_eq_left pos]
  exact ⟨Nat.le_refl _, rfl⟩

def fallback (op : Logical) : Tree Atom :=
  .bin op (.leaf .input) (.leaf (.lit (.big 7)))

theorem falsy_or_absent :
    (concrete (.big 0)).cost (fallback .coalesce) = 3 ∧
    (concrete (.big 0)).cost (fallback .orOp) = 4 ∧
    (concrete .undef).cost (fallback .coalesce) = 4 ∧
    (concrete (.flag false)).cost (fallback .andOp) = 3 := by
  decide +kernel

-- The exact symbolic budget needs the supported-index side condition.
-- Accessing index 8 distinguishes lengths 8 and 9 in the same shape.
def ninth : Tree Atom :=
  .bin .andOp (.leaf (.unit false 8)) (.leaf .input)

theorem unsupported_index :
    let eight := Datum.text [0,1,2,3,4,5,6,7]
    let nine := Datum.text [0,1,2,3,4,5,6,7,8]
    ninth.all Atom.supported = false ∧ eight.shape = nine.shape ∧
    (concrete eight).cost ninth = 3 ∧ (concrete nine).cost ninth = 4 ∧
    (symbolic nine.shape).cost ninth = 3 := by
  decide +kernel

theorem no_vacuity : ¬Valid (textBranch (.const false)) := by
  intro claim
  have pos := (Function.budget_pos_iff
    (f := textBranch (.const false)) rfl).mpr claim.1
  rw [estimate.2.2.2] at pos
  exact Nat.lt_irrefl _ pos

theorem attained :
    ∃ x, Admits (textBranch (.const true)) x ∧
      drive (concrete x) 5 (.visit branch []) = none :=
  (Function.budget_exhausted_iff (f := textBranch (.const true)) rfl).mp
    (by rw [estimate.2.1]; decide)

-- The concrete analyzer also checks the Number representatives, including
-- the binary64 exponent boundary, before reaching its first text sample.
set_option exponentiation.threshold 4096

theorem certified :
    ∀ x, Admits (textBranch (.const true)) x →
      drive (concrete x) 6 (.visit branch []) = some ((textBranch (.const true)).post.result x) := by
  have run := analyze_budget (textBranch (.const true)) (n := 6) (Nat.le_of_eq estimate.2.1)
  have verdict : analyze (textBranch (.const true)) = .proved (.text []) := by rfl
  rw [verdict] at run
  exact run.2

theorem counterexample :
    let broken := { textBranch (.const true) with post := .lit (.flag false) }
    BudgetClaim broken 6 (.refuted (.text [])) := by
  exact analyze_budget _ (Nat.le_refl 6)

theorem boundary :
    let unsafeRead := { textBranch (.const true) with body := .leaf (.unit false 0) }
    BudgetClaim unsafeRead 1 (.blocked (.text [])) := by
  exact analyze_budget _ (Nat.le_refl 1)

end JsProof.Values.CostTests

#print axioms JsProof.Values.Interpreter.measured
#print axioms JsProof.Values.Interpreter.cost
#print axioms JsProof.Values.Interpreter.measured_eval
#print axioms JsProof.Values.Interpreter.cost_bin
#print axioms JsProof.Values.Interpreter.cost_cond
#print axioms JsProof.Values.Ticks
#print axioms JsProof.Values.Ticks.chain
#print axioms JsProof.Values.Ticks.within
#print axioms JsProof.Values.Ticks.minimal
#print axioms JsProof.Values.evaluate_cost
#print axioms JsProof.Values.cost_le_bound
#print axioms JsProof.Values.cost_pos
#print axioms JsProof.Values.ticks_cost_iff
#print axioms JsProof.Values.within_cost_iff
#print axioms JsProof.Values.drive_cost_iff
#print axioms JsProof.Values.drive_none_iff
#print axioms JsProof.Values.drive_at_cost
#print axioms JsProof.Values.drive_one_short
#print axioms JsProof.Values.Interpreter.map_cost
#print axioms JsProof.Values.Interpreter.map_drive
#print axioms JsProof.Values.cost_exact
#print axioms JsProof.Values.drive_exact
#print axioms JsProof.Values.cost_same_shape
#print axioms JsProof.Values.drive_symbolic_iff
#print axioms JsProof.Values.Function.costOnShape
#print axioms JsProof.Values.Function.budget
#print axioms JsProof.Values.Function.budget_le_bound
#print axioms JsProof.Values.Function.budget_le_iff
#print axioms JsProof.Values.Function.budget_attained
#print axioms JsProof.Values.Function.budget_pos_iff
#print axioms JsProof.Values.Function.budget_iff
#print axioms JsProof.Values.Function.budget_exhausted_iff
#print axioms JsProof.Values.Function.budget_valid_iff
#print axioms JsProof.Values.BudgetClaim
#print axioms JsProof.Values.budget_claim
#print axioms JsProof.Values.analyze_budget
#print axioms JsProof.Values.CostTests.estimate
#print axioms JsProof.Values.CostTests.abrupt
#print axioms JsProof.Values.CostTests.empty_string
#print axioms JsProof.Values.CostTests.one_unit
#print axioms JsProof.Values.CostTests.falsy_or_absent
#print axioms JsProof.Values.CostTests.unsupported_index
#print axioms JsProof.Values.CostTests.no_vacuity
#print axioms JsProof.Values.CostTests.attained
#print axioms JsProof.Values.CostTests.certified
#print axioms JsProof.Values.CostTests.counterexample
#print axioms JsProof.Values.CostTests.boundary
