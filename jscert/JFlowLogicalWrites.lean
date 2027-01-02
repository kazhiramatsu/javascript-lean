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
    Runs sys (exec m (stmt op key e)) s out t ↔
      Runs sys (exec m (Writes.statement key e)) s out t := by
  rw [stmt,Writes.statement,exec,exec,Act.discard,Act.discard]
  apply through
  intro b v
  rw [read_iff scope bound,Flow.replaceValue,hit,Writes.assign_iff]
  rfl

theorem skipped (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (hit : shortCircuit op (big (f key)) = some false) :
    Runs sys (exec m (stmt op key e)) s (.ok ()) s := by
  rw [stmt,exec,Act.discard,through (fun {_ _} => read_iff scope bound),Flow.replaceValue,hit]
  exact .done

def choose (bound : key ∈ keys) (rule : ∀ i, shortCircuit op (big i) = some (value i))
    (rhs : Calculation m keys e) : Pieces.Piece m keys rights (stmt op key e) where
  compute f := if value (f key) then Writes.commit (rights key) key (rhs.compute f) else .ok []
  needs cs h f := value (f key) = true → rhs.needs cs h f
  covered := by
    intro cs ok h f _
    exact rhs.covered ok _ _
  runs := by
    intro cs s f gate scope
    have hit := rule (f key)
    cases run : value (f key) <;> rw [run] at hit
    · exact ⟨s,skipped scope bound hit,rfl,rfl,Journal.Valid.nil,rfl⟩
    · obtain ⟨t,ran,apart⟩ := (Writes.assign bound rhs).runs (gate run) scope
      exact ⟨t,(taken scope bound hit).mpr ran,apart⟩
  required := by
    intro cs s f out t scope run selected
    have hit := rule (f key)
    rw [selected] at hit
    exact (Writes.assign bound rhs).required scope ((taken scope bound hit).mp run)

end JsProof.JSCert.FlowBridge.LogicalWrites
