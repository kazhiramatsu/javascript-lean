import Test262Callback
import FlowProfileCompose

/-!
Assemble a Test262 callback script out of Flow plans. Operand evaluation,
declaration instantiation and primitive property operations use the
profile's unchanged representation. All array calls go through the
shared Flow algorithm, including calls nested in an assertion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.CallbackComposition
open CallbackScripts (Table Realm Statement)
open Flow (Runs)
open Flow.Callback.Profile (machine action modify require Accounts Performs bounded)
abbrev Program (A : Type) := Flow.Callback.Profile.Code CallbackScripts.State A

variable {fs : Table} {h t : Realm}

def call (fs : Table) (c : CallbackScripts.Call) : Program (Objects.Completion Objects.Value) :=
  (action fun u => c.request u).bind fun r =>
    bounded (CallbackScripts.ops fs) r SearchScripts.budget

theorem call_exact (c : CallbackScripts.Call) :
    Accounts (CallbackScripts.ops fs) h (call fs c) (c.eval fs h) := by
  rw [call,CallbackScripts.Call.eval]
  exact (Accounts.action (fun u => c.request u)).bind fun _ _ => Accounts.bounded _ _ _ _

theorem invocation {c : CallbackScripts.Call} {v : Objects.Completion Objects.Value} (log) :
    (∃ seen, Runs (machine (CallbackScripts.ops fs)) (call fs c) ⟨h,log⟩ v ⟨t,seen⟩) ↔
      CallbackScripts.Invoked fs h c (v,t) :=
  (call_exact c log v t).trans (CallbackScripts.call_iff _ _ _ _)

def expression (fs : Table) : CallbackScripts.Expr → Program Objects.Value
  | .input v => action v.eval
  | .hasOwn base key => action fun u =>
    (SearchEffects.evalTerm u base).bind fun
      | (.object i,t) => do
        let o ← t.node i
        let k ← key.eval (SearchEffects.project t)
        return (Objects.ArrayCallback.boolean (o.own k).isSome,t)
      | _ => none
  | .call c => (call fs c).bind fun
    | .normal v => .done v
    | _ => .blocked "unexpected abrupt expression"

theorem expression_exact (e : CallbackScripts.Expr) :
    Accounts (CallbackScripts.ops fs) h (expression fs e) (e.eval fs h) := by
  cases e with
  | input v => exact Accounts.action v.eval
  | hasOwn base key =>
    rw [expression,CallbackScripts.Expr.eval]
    apply Accounts.action
  | call c =>
    rw [expression,CallbackScripts.Expr.eval]
    apply (call_exact c).chain
    intro x t
    cases x with
    | normal => exact .pure
    | _ => exact .blocked _

theorem computes {e : CallbackScripts.Expr} {v : Objects.Value} (log) :
    (∃ seen, Runs (machine (CallbackScripts.ops fs)) (expression fs e) ⟨h,log⟩ v ⟨t,seen⟩) ↔
      CallbackScripts.Computes fs h e v t :=
  (expression_exact e log v t).trans (CallbackScripts.expr_iff _ _ _ _ _)

end JsProof.Test262.CallbackComposition
