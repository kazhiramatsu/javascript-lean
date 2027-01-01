import FlowBindStages
import FlowConstructionRun

/-!
Control flow for the three short-circuit expressions. The first
completion selects at most one continuation. The result is a value
regardless of which operand supplied it.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
variable {m : Module} {sys : Machine} {a b : Expr} {s u t : World}
  {x y : Val} {r : Reply} {op : Binary}

def useRight : Values.Logical → Val → Bool
  | .coalesce, v => nullish v
  | .andOp, v => truth v
  | .orOp, v => !truth v

theorem short_option (l : Values.Logical) (x : Val) :
    shortCircuit (Bridge.logical l) x = some (useRight l x) := by
  cases l <;> rfl

theorem Runs.logical_iff (l : Values.Logical) :
    Runs sys (eval m (.binary (Bridge.logical l) a b)) s r t ↔
      Follows sys s (eval m a) (fun v w q z =>
        if useRight l v then Runs sys (eval m b) w q z else q = .ok v ∧ z = w) r t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply Runs.then_iff
  intro v w q z
  rw [combine,short_option]
  cases useRight l v with
  | true => exact Iff.rfl
  | false => exact Runs.done_iff.trans (and_congr eq_comm eq_comm)

theorem Runs.skip_right (left : Runs sys (eval m a) s (.ok x) u)
    (skip : shortCircuit op x = some false) :
    Runs sys (eval m (.binary op a b)) s (.ok x) u := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply left.thenDo
  rw [combine,skip]
  exact .done

theorem Runs.take_right (left : Runs sys (eval m a) s (.ok x) u)
    (take : shortCircuit op x = some true) (right : Runs sys (eval m b) u r t) :
    Runs sys (eval m (.binary op a b)) s r t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply left.thenDo
  rw [combine,take]
  exact right

theorem Runs.coalesce (left : Runs sys (eval m a) s (.ok x) u)
    (fallback : nullish x = true → Runs sys (eval m b) u (.ok y) u) :
    Runs sys (eval m (.binary .coalesce a b)) s (.ok (if nullish x then y else x)) u := by
  cases test : nullish x with
  | false => exact left.skip_right (congrArg some test)
  | true => exact left.take_right (congrArg some test) (fallback test)

end JsProof.Flow
