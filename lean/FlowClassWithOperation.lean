import FlowClassWithResolve

/-! Save the reference before evaluating the right-hand side. Arithmetic
    updates read and write through that same reference in the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def operand (scope : Scope) (strict : Bool) (a : Atom) : Built (value scope strict a) := by
  cases a with
  | name x => exact identifier scope strict x
  | value v => exact expression scope (.value v)
  | unscopables => exact expression scope .unscopables
  | empty => exact expression scope .empty

def increment (strict : Bool) (r : Reference) (step : V) : Built (update strict r step) := by
  apply (loadRef strict r).follow
  intro v
  apply (sum v step).follow
  intro total
  exact storeRef strict r total

def executeOp (scope : Scope) (strict : Bool) (op : Op) : Built (operation scope strict op) := by
  cases op with
  | read x invoke =>
    apply (identifier scope strict x).follow
    intro v
    cases invoke with
    | false => exact result ()
    | true =>
      apply (require (decide (v = Objects.Value.object objectCtor))).follow
      intro _
      apply (computed (f := fun s => some (s.fresh ProxyCall.dataObject))
        (fresh ProxyCall.dataObject) (fresh_effect ProxyCall.dataObject)).follow
      intro _
      exact result ()
  | store x rhs =>
    apply (resolveAt x scope).follow
    intro r
    apply (operand scope strict rhs).follow
    intro v
    exact storeRef strict r v
  | update x step =>
    apply (resolveAt x scope).follow
    intro r
    exact increment strict r step

end JsProof.Test262.ProxyWith.ScopeFlow
