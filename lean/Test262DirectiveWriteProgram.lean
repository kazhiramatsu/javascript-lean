import Test262DirectiveWriteTransfer

/-!
Caller and callee prologues are independent. An enclosing directive is
inherited by declarations, ordinary expressions and accessor closures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number)

structure Program where
  action : Action
  parent : Body
  own : Body
  expectError : Bool
  deriving Repr, Lean.ToExpr

def Program.strict (p : Program) := effective (localMode p.parent) p.own

def approved (p : Program) := decide (aborts p.action p.strict = p.expectError)

def Observed (p : Program) :=
  (p.strict = true ↔ Directive.Active p.parent ∨ Directive.Active p.own) ∧
  OutcomeSeen p.action p.strict ∧ aborts p.action p.strict = p.expectError

theorem approved_iff : approved p = true ↔ Observed p := by
  rw [approved,decide_eq_true_eq]
  refine ⟨fun h => ⟨?_,observed ..,h⟩,fun h => h.2.2⟩
  rw [Program.strict,Directive.strict_iff,Directive.active_iff]

theorem Observed.propagates (ok : Observed p) (error : p.expectError = true) :
    execute p.action p.strict = some (.throwValue (.object 5),after p.action p.strict) ∧
    (after p.action p.strict).node 0 = some p.action.globals := by
  have stop := ok.2.2.trans error
  exact ⟨(interrupt stop).1,(interrupt stop).2.2.2.1⟩

theorem Observed.publishes (ok : Observed p) (clear : p.expectError = false)
    (writes : p.action ≠ .duplicate) :
    ((after p.action p.strict).node 0).bind (·.own target) = some (.fresh nilValue) := by
  have no := ok.2.2.trans clear
  unfold aborts at no
  rw [decide_eq_true writes,Bool.and_true] at no
  rw [no]
  exact (published _ writes).2

end JsProof.Test262.DirectiveWrite
