import Test262IntlRangeErrorsCheck
import Test262IntlRangeErrorsSetup

/-!
Preserve source arity. Unspecified arguments pad to undefined only
when the built-in reads its parameters. Fresh symbol expressions use
different identities across operands and across separate assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Intl.Endpoints
open Scene (Clock V)

inductive Arguments where
  | none
  | one (x : Term)
  | both (x y : Term)
  deriving Repr, Lean.ToExpr, DecidableEq

def Arguments.before : Arguments → Term
  | .none => undef
  | .one v | .both v _ => v

def Arguments.after : Arguments → Term
  | .both _ v => v
  | _ => undef

def Arguments.values (clock : Clock) (supply : Nat) : Arguments → List V
  | .none => []
  | .one v => [Term.value clock supply v]
  | .both v w => [Term.value clock supply v,Term.value clock (supply+1) w]

theorem Arguments.padded (clock : Clock) (supply : Nat) (args : Arguments) :
    pair (args.values clock supply) =
      (Term.value clock supply args.before,Term.value clock (supply+1) args.after) := by
  cases args <;> rfl

structure Trial where
  method : Method
  args : Arguments
  expected : Failure
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  setup : Setup
  trials : List Trial
  deriving Repr, Lean.ToExpr

def describes : Term → Bool
  | .symbol n => (NumberText.render (.ofNat n)).isSome
  | _ => true

def Trial.check (s : Setup) (r : Trial) :=
  decide (r.method.service = s.service) &&
  describes r.args.before && describes r.args.after &&
  decide (evaluate r.method r.args.before r.args.after = some r.expected)

def verify (p : Program) :=
  !p.trials.isEmpty && p.trials.all (Trial.check p.setup)

end JsProof.Test262.IntlRangeErrors
