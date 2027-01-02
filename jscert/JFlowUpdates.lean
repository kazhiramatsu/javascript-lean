import JFlowModify

/-!
Updating a BigInt local returns the appropriate old or new value.
The two forms are interchangeable only in a discarded-value context.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Updates
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings Modify
variable {m : Module} {s t : World} {sys : Machine} {keys : List String} {f : InputsByName}
  {rights : Rights} {key : String} {ss : List Stmt} {inc post : Bool}
  {out : Flow.Exit Unit} {r : Reply}

def delta (inc : Bool) (x : Int) := if inc then x + 1 else x - 1

def op (inc : Bool) : Binary := if inc then .add else .sub

theorem update_iff (scope : Scope m s keys f rights) (bound : key ∈ keys) :
    Runs sys (eval m (.update inc post (.ident key))) s r t ↔
      Runs sys (Act.bind (Act.assignLocal key (big (delta inc (f key)))) fun _ =>
        Act.pure (if post then big (f key) else big (delta inc (f key)))) s r t := by
  have named : Runs sys (evaluate m (.ident key)) s (.ok (.ref (.localVar key))) s := .done
  have pinned : Runs sys (pin m (.localVar key)) s (.ok (.localVar key)) s := .done
  have read : Runs sys (Act.read m (.localVar key)) s (.ok (big (f key))) s :=
    Runs.localValue (scope.base.read key bound)
  rw [eval,evaluate,Runs.force_bind_iff,Application.next_iff named,Flow.update,
    Application.next_iff pinned,Application.next_iff read]
  cases inc <;> rfl

theorem one (scope : Scope m s keys f rights) (bound : key ∈ keys) :
    Runs sys (eval m (.modify (op inc) (.ident key) (.lit (big 1)))) s r t ↔
      Runs sys (Act.assignLocal key (big (delta inc (f key)))) s r t := by
  rw [read_iff scope bound,eval,evaluate]
  cases inc <;> rfl

theorem discarded (scope : Scope m s keys f rights) (bound : key ∈ keys) :
    Runs sys (exec m (.expr (.update inc post (.ident key)))) s out t ↔
      Runs sys (exec m (.expr (.modify (op inc) (.ident key) (.lit (big 1))))) s out t := by
  rw [exec,exec,Act.discard,Act.discard,through (fun {_ _} => update_iff scope bound),
    through (fun {_ _} => one scope bound),assoc]
  rfl

def step (bound : key ∈ keys)
    (rhs : Calculation m keys (.binary (op inc) (.ident key) (.lit (big 1))))
    (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (.expr (.update inc post (.ident key)) :: ss) rights := by
  have strict : ∀ v, shortCircuit (op inc) v = none := by intro _; cases inc <;> rfl
  exact reuse (eager bound strict rhs tail) fun scope => discarded scope bound

end JsProof.JSCert.FlowBridge.Updates
