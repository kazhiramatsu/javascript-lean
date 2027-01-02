import JFlowUpdates

/-!
Logical assignment suppresses both the RHS and the write on a short
circuit. In particular a const binding can be a legal destination on
a path where the assignment is skipped.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.LogicalWrites
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings Modify
variable {m : Module} {s t : World} {sys : Machine} {keys : List String} {f : InputsByName}
  {rights : Rights} {key : String} {ss : List Stmt} {value : Int → Bool}
  {op : Binary} {e : Flow.Expr} {out : Flow.Exit Unit}

def stmt (op : Binary) (key : String) (e : Flow.Expr) :=
  Stmt.expr (.modify op (.ident key) e)

theorem taken (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (hit : shortCircuit op (big (f key)) = some true) :
    Runs sys (execList m (stmt op key e :: ss)) s out t ↔
      Runs sys (execList m (Writes.statement key e :: ss)) s out t := by
  rw [execList,execList]
  apply through
  intro a u
  rw [stmt,Writes.statement,exec,exec,Act.discard,Act.discard]
  apply through
  intro b v
  rw [read_iff scope bound,Flow.replaceValue,hit,Writes.assign_iff]
  rfl

theorem skipped (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (hit : shortCircuit op (big (f key)) = some false) :
    Runs sys (execList m (stmt op key e :: ss)) s out t ↔ Runs sys (execList m ss) s out t := by
  rw [execList]
  have idle : Runs sys (exec m (stmt op key e)) s (.ok ()) s := by
    rw [stmt,exec,Act.discard,through (fun {_ _} => read_iff scope bound),Flow.replaceValue,hit]
    exact .done
  exact Application.next_iff idle

def choose (bound : key ∈ keys) (rule : ∀ i, shortCircuit op (big i) = some (value i))
    (rhs : Calculation m keys e) (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (stmt op key e :: ss) rights where
  compute f := if value (f key) then (Writes.assign bound rhs tail).compute f else tail.compute f
  needs cs h f := if value (f key) then (Writes.assign bound rhs tail).needs cs h f
    else tail.needs cs h f
  covered := by
    intro cs ok h f
    split
    · exact (Writes.assign bound rhs tail).covered ok _ _
    · exact tail.covered ok _ _
  runs := by
    intro cs s f gate scope
    have hit := rule (f key)
    cases run : value (f key) <;> rw [run] at hit gate
    · obtain ⟨t,ran,apart⟩ := tail.runs gate scope
      exact ⟨t,(skipped scope bound hit).mpr ran,apart⟩
    · obtain ⟨t,ran,apart⟩ := (Writes.assign bound rhs tail).runs gate scope
      exact ⟨t,(taken scope bound hit).mpr ran,apart⟩
  required := by
    intro cs s f out t scope run
    have hit := rule (f key)
    cases flag : value (f key) <;> rw [flag] at hit
    · exact tail.required scope ((skipped scope bound hit).mp run)
    · exact (Writes.assign bound rhs tail).required scope ((taken scope bound hit).mp run)

end JsProof.JSCert.FlowBridge.LogicalWrites
