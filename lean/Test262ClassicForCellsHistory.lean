import Test262ClassicForCellsRun

/-!
Postconditions expose lexical addresses as well as returned values. The same binding can be captured by different functions. A final test can overwrite an earlier capture before leaving the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCells
open ForOf.Lexical (Address Answer Atom Closure globals)

def observed : Form → List Site
  | .boundary .. => [.first,.second]
  | .change .. => [.before,.test,.body,.update]
  | .opening .. => [.before,.decl,.test,.body,.update]
  | .closing .. => [.body,.update,.test,.outside]

def addresses (f : Form) : List (Option Address) :=
  (observed f).map (result f).state.address

def calls (f : Form) : List (Option Answer) :=
  (observed f).map (result f).state.invoke

def values : Form → List Atom
  | .boundary a b => [a,b]
  | .change a b => [a,b,b,b]
  | .opening a b => [a,b,b,b,b]
  | .closing a b => [b,b,b,a]

def sites : Form → List (Option Address)
  | .boundary .. => [some (.iteration 1),some (.iteration 2)]
  | .change .. =>
    [some (.iteration 0),some (.iteration 1),some (.iteration 1),some (.iteration 2)]
  | .opening .. =>
    [some .outer,some (.iteration 0),some (.iteration 1),some (.iteration 1),some (.iteration 2)]
  | .closing .. => [some (.iteration 1),some (.iteration 2),some (.iteration 2),none]

theorem phases (f : Form) : addresses f = sites f := by cases f <;> rfl

theorem values_at_exit (f : Form) : calls f = (values f).map (fun x => some (.normal x)) := by
  cases f <;> rfl

/-- The final false test still assigns a fresh function in the closing form.
Its environment is the one used by the preceding increment. -/
theorem final_test (outside x : Atom) :
    let s := (result (.closing outside x)).state
    s.probes.map Prod.fst = [.test,.update,.body,.test] ∧
    s.address .test = s.address .update ∧ s.address .test ≠ s.address .body ∧
    s.cell.leave = some (.normal outside) :=
  ⟨rfl,rfl,(fun h => nomatch h),rfl⟩

/-- The if statement returns its selected assignment's function.
Replacing it with the first assignment's function would change this result. -/
theorem carried (first second : Atom) :
    let s := (result (.boundary first second)).state
    s.carried = lookup .second s.probes ∧
    s.carried.bind (fun c => c.invoke s.cell.memory) = some (.normal second) ∧
    s.address .first ≠ s.address .second :=
  ⟨rfl,rfl,(fun h => nomatch h)⟩

theorem short_circuit (a b : Atom) :
    let s := (result (.change a b)).state
    s.probes.map Prod.fst = [.update,.body,.test,.before] ∧
    s.invoke .before = some (.normal a) ∧ s.invoke .test = some (.normal b) ∧
    s.address .test = s.address .body ∧ s.address .test ≠ s.address .update :=
  ⟨rfl,rfl,rfl,rfl,(fun h => nomatch h)⟩

structure Program where
  form : Form
  expected : List Answer
  deriving Lean.ToExpr

def check (p : Program) := decide (calls p.form = p.expected.map some)

structure Observed (p : Program) : Prop where
  ran : ClassicFor.Execution (loop p.form) [] (steps p.form) (launch p.form) (result p.form)
  exactSites : addresses p.form = sites p.form
  semantic : calls p.form = (values p.form).map (fun x => some (.normal x))
  matched : calls p.form = p.expected.map some

theorem check_iff {p} : check p = true ↔ Observed p :=
  ⟨fun h => ⟨exact _,phases _,values_at_exit _,of_decide_eq_true h⟩,fun h => decide_eq_true h.matched⟩

end JsProof.Test262.ClassicForCells
