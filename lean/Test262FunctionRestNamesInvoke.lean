import Test262FunctionRestNamesConcat

/-! The arrow has no fixed formal and adds a literal. The ordinary function binds its first actual to x and takes the rest from the remaining actuals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

structure Case where
  form : Form
  rest : Name
  addend : Nat
  tail : List Nat
  expected : Text
  deriving Lean.ToExpr

def Case.args (c : Case) :=
  match c.form with
  | .arrow => c.tail
  | .ordinary => c.addend :: c.tail

def verify (c : Case) := decide (output c.tail c.addend = some c.expected)

def Called (c : Case) :=
  (c.form.signature c.rest false).Legal ∧ Names.Permitted false c.rest.req ∧
  Bindings.RestProduction .formals .identifier .closing ∧
  c.args.drop c.form.required = c.tail ∧ Produces c.tail c.addend c.expected

theorem called {c} (ok : verify c = true) : Called c := by
  obtain ⟨a,b,d⟩ := admitted c.form c.rest
  refine ⟨a,b,d,?_,produced (of_decide_eq_true ok)⟩
  unfold Case.args
  cases c.form <;> rfl

inductive Passed : List Case → Prop
  | done : Passed []
  | next {c cs} : Called c → Passed cs → Passed (c::cs)

theorem passed {cs} (ok : List.all cs verify = true) : Passed cs := by
  induction cs with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (called a) (ih b)

end JsProof.Test262.FunctionRestNames
