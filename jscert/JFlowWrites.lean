import JFlowControl

/-!
An assignment through a local reference computes its RHS before
checking mutability. A failed write or RHS skips the remaining statements.
Only a committed write can affect subsequent reads and calls.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Writes
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings
variable {m : Module} {s t : World} {sys : Machine} {keys : List String} {f : InputsByName}
  {rights : Rights} {key : String} {e : Flow.Expr} {ss : List Stmt} {v : Int}
  {out : Flow.Exit Unit}

def statement (name : String) (e : Flow.Expr) := Stmt.expr (.assign (.ident name) e)

theorem assign_iff {r : Reply} :
    Runs sys (eval m (.assign (.ident key) e)) s r t ↔
      Runs sys (Act.bind (eval m e) (Act.assignLocal key)) s r t := by
  have named : Runs sys (evaluate m (.ident key)) s (.ok (.ref (.localVar key))) s := .done
  rw [eval,evaluate,Runs.force_bind_iff,Application.next_iff named]
  rfl

theorem written (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (mutable : rights key = true) :
    Runs sys (Act.assignLocal key (big v)) s (.ok (big v)) (changed s key v) := by
  apply Runs.read
  rw [Bindings.assignment scope bound,mutable]
  exact .write .done

theorem denied (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (locked : rights key = false) :
    Runs sys (Act.assignLocal key (big v)) s (.error .typeError) s := by
  apply Runs.read
  rw [Bindings.assignment scope bound,locked]
  exact .done

theorem execute {r : Reply} (run : Runs sys (Act.bind (eval m e) (Act.assignLocal key)) s r t) :
    Runs sys (exec m (statement key e)) s (r.map fun _ => ()) t := by
  rw [statement,exec,Act.discard]
  cases r with
  | ok => exact (assign_iff.mpr run).thenDo .done
  | error => exact Application.stop (assign_iff.mpr run)

theorem head (run : Runs sys (exec m (statement key e)) s out t) :
    ∃ r u, Runs sys (eval m e) s r u := by
  rw [statement,exec,Act.discard] at run
  obtain ⟨_,_,step⟩ := Application.prefix_run run
  exact Application.prefix_run (assign_iff.mp step)

def assign (bound : key ∈ keys) (rhs : Calculation m keys e)
    (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (statement key e :: ss) rights where
  compute f := step (rhs.compute f) fun v =>
    if rights key then tail.compute (put key v f) else .error .typeError
  needs cs h f := rhs.needs cs h f ∧ after (rhs.compute f)
    (fun v => rights key = true → tail.needs cs h (put key v f))
  covered := by
    intro cs ok h f
    exact ⟨rhs.covered ok _ _,after_iff.mpr (fun _ _ _ => tail.covered ok _ _)⟩
  runs := by
    intro cs s f gate scope
    have first := rhs.runs gate.1 scope.base
    cases val : rhs.compute f with
    | error err =>
      rw [val] at first
      exact ⟨s,Runs.abrupt (execute (key := key) (Application.stop first)),rfl,rfl⟩
    | ok v =>
      rw [val] at first
      cases write : rights key with
      | false =>
        have fail := first.thenDo (k := Act.assignLocal key) (denied scope bound write)
        exact ⟨s,Runs.abrupt (execute fail),rfl,rfl⟩
      | true =>
        have ok := first.thenDo (k := Act.assignLocal key) (written scope bound write)
        obtain ⟨t,later,same,len⟩ := tail.runs (s := changed s key v)
          (after_iff.mp gate.2 v val write) (stored scope bound)
        exact ⟨t,Runs.sequence (execute ok) later,same,len.trans Bindings.depth⟩
  required := by
    intro cs s f out t scope run
    rw [execList] at run
    obtain ⟨_,_,prefixRun⟩ := Application.prefix_run run
    obtain ⟨_,_,evaled⟩ := head prefixRun
    have gate := rhs.required scope.base evaled
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v val write
    have first := rhs.runs gate scope.base
    rw [val] at first
    have ok := first.thenDo (k := Act.assignLocal key) (written scope bound write)
    exact tail.required (s := changed s key v) (stored scope bound)
      ((Application.next_iff (execute ok)).mp run)

end JsProof.JSCert.FlowBridge.Writes
