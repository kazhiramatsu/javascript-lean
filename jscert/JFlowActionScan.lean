import JFlowActionReader

/-!
Compile value-producing writes in operands, conditions and argument
lists. Binding membership, writable flags and known destinations come
from the enclosing function and its lexical scope.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

open LinkCalls
variable {context : Flow.Decl}

def action (table : Table m) (depth : Nat)
    (read : NumericReader m context rights) (guard : TestReader m context rights) :
    NumericReader m context rights
  | .assign (.ident key) rhs => do
    if bound : context.params.any (fun x => x == key) then
      return assign (FlowBridge.Arguments.present bound) (← read rhs)
    else none
  | .modify op (.ident key) rhs => do
    if bound : context.params.any (fun x => x == key) then
      applyModify op (FlowBridge.Arguments.present bound) (← read rhs) (expression table context depth rhs)
    else none
  | .update inc post (.ident key) =>
    if bound : context.params.any (fun x => x == key) then
      some (update (FlowBridge.Arguments.present bound) inc post)
    else none
  | .unary .pos e => do return unary .plus (← read e)
  | .unary .neg e => do return unary .minus (← read e)
  | .unary .complement e => do return unary .bits (← read e)
  | .binary op l r => do applyBinary op (← read l) (← read r) (expression table context depth r)
  | .choose c a b => do return conditional (← guard c) (← read a) (← read b)
  | .comma a b => do return comma (← guard a) (← read b)
  | .call (.ident key) args => do namedEffect table key (← collect read args)
  | e => do return lift (← expression table context (depth+1) e)

def guardAction (read : NumericReader m context rights)
    (guard : TestReader m context rights) (current : NumericReader m context rights) :
    TestReader m context rights
  | .lit (.primitive (.flag b)) => some (test (Condition.literal b))
  | .unary .not a => do return negate (← guard a)
  | .binary .andOp a b => do return andThen (← guard a) (← guard b)
  | .binary .orOp a b => do return orElseValue (← guard a) (← guard b)
  | .binary .coalesce a b => do return coalesce (← guard a) (← guard b)
  | .binary .eq a b => do return comparison .eq (← read a) (← read b)
  | .binary .ne a b => do return comparison .ne (← read a) (← read b)
  | .binary .lt a b => do return comparison .lt (← read a) (← read b)
  | .binary .le a b => do return comparison .le (← read a) (← read b)
  | .binary .gt a b => do return comparison .gt (← read a) (← read b)
  | .binary .ge a b => do return comparison .ge (← read a) (← read b)
  | .binary (.loose inv) a b => do return comparison (.loose inv) (← read a) (← read b)
  | .choose c a b => do return conditional (← guard c) (← guard a) (← guard b)
  | .comma a b => do return comma (← guard a) (← guard b)
  | e => do return truthOf (← current e)

def compile (table : Table m) (context : Flow.Decl) (rights : Rights) :
    Nat → NumericReader m context rights × TestReader m context rights
  | 0 => (fun _ => none, fun _ => none)
  | n+1 =>
    let sub := compile table context rights n
    let current := action (context:=context) table n sub.1 sub.2
    (current,guardAction sub.1 sub.2 current)

theorem inferred_iff (table : Table m) (n : Nat)
    (supported : ((compile table context rights n).1 e).isSome = true)
    (scope : Scope m s context.params f rights) {out : Reply} :
    let code := ((compile table context rights n).1 e).get supported
    Runs (guarded m cs) (eval m e) s out t ↔
      code.needs cs s.heap f ∧ out = (code.compute f).exit big ∧
        t = Journal.run s (code.compute f).log :=
  by intro code; exact code.iff scope

end JsProof.JSCert.FlowBridge.Effects
