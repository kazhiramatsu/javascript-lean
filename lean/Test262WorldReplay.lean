import Test262StringState

/-! Replay blocks of a stateful list evaluator on a projected
script heap. A checkpoint proposes only newly allocated nodes.
The kernel compares the full next world, including every old
node and all extra state. A mutation of an earlier object or a
change to the environment cannot pass this checkpoint scheme. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WorldReplay
open StringScripts (World)

structure Delta where
  nodes : List Objects.Object
  deriving Lean.ToExpr

def checkpoint (start : World) (ds : List Delta) : Nat → World
  | 0 => start
  | n+1 => {start with nodes := start.nodes ++ (ds.take (n+1)).flatMap Delta.nodes}

variable {α : Type}
abbrev Action (α : Type) := World → α → Option World

def run (f : Action α) : World → List α → Option World
  | h,[] => some h
  | h,r :: rest => do run f (← f h r) rest

theorem continue_after (f : Action α) (h : World) (xs ys : List α) :
    run f h (xs ++ ys) = (run f h xs).bind (fun t => run f t ys) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,run,run]
    cases f h x with
    | none => rfl
    | some t => exact ih t

def Step (start : World) (f : Action α) (size : Nat) (xs : List α) (ds : List Delta) (n : Nat) :=
  run f (checkpoint start ds n) ((xs.drop (n*size)).take size) =
    some (checkpoint start ds (n+1))

def Pending (start : World) (f : Action α) (size : Nat) (xs : List α)
    (ds : List Delta) (n : Nat) :=
  (run f (checkpoint start ds n) (xs.drop (n*size))).isSome = true

theorem split_at (xs : List α) (n size : Nat) :
    (xs.drop (n*size)).take size ++ xs.drop ((n+1)*size) = xs.drop (n*size) := by
  rw [Nat.succ_mul,← List.drop_drop,List.take_append_drop]

variable {f : Action α}

theorem resume (here : Step h f size xs ds n) (rest : Pending h f size xs ds (n+1)) :
    Pending h f size xs ds n := by
  unfold Pending
  rw [← split_at xs n size,continue_after,here]
  exact rest

theorem checked (ok : Pending h f size xs ds 0) : (run f h xs).isSome = true := by
  unfold Pending at ok
  rw [Nat.zero_mul,List.drop_zero,checkpoint] at ok
  exact ok

end JsProof.Test262.WorldReplay
