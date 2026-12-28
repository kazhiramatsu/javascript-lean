import Test262RegExpSubclassFor

/-! State-preserving proof replay for sample tables. One proof covers
one complete event, including all effects of its nested calls. Only
new nodes, private state and the new cursor need to be proposed.
The comparison is against the entire post-state, so mutation of an
earlier object cannot be hidden. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass.ForOf.Cuts
open Objects
open Objects.Iteration
open StringScripts (State)

structure Delta where
  nodes : List Object
  extra : State
  source : Option ObjectId
  kind : Indexed.Kind
  index : Nat
  deriving Lean.ToExpr

def delta (before after : Scene) : Delta :=
  ⟨after.heap.nodes.drop before.heap.nodes.length,after.heap.extra,
    after.cursor.source,after.cursor.kind,after.cursor.index⟩

def checkpoint (ds : List Delta) : Nat → Scene
  | 0 => initial
  | n+1 =>
    match ds.drop n with
    | [] => initial
    | d :: _ =>
      let nodes := initial.heap.nodes ++ (ds.take (n+1)).flatMap Delta.nodes
      ⟨⟨nodes,d.extra⟩,d.source,d.kind,d.index⟩

variable {α : Type} {f : Call α} {xs : List (Event α)} {ds : List Delta}

def Step (f : Call α) (xs : List (Event α)) (ds : List Delta) (n : Nat) :=
  run f (checkpoint ds n) ((xs.drop n).take 1) = some (checkpoint ds (n+1))

def Pending (f : Call α) (xs : List (Event α)) (ds : List Delta) (n : Nat) :=
  (run f (checkpoint ds n) (xs.drop n)).isSome = true

theorem continue_after (w : Scene) (xs ys : List (Event α)) :
    run f w (xs ++ ys) = (run f w xs).bind (fun t => run f t ys) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,run,run]
    cases next f w x with
    | none => rfl
    | some t => exact ih t

theorem resume (here : Step f xs ds n) (tail : Pending f xs ds (n+1)) :
    Pending f xs ds n := by
  have split : (xs.drop n).take 1 ++ xs.drop (n+1) = xs.drop n := by
    rw [← List.drop_drop,List.take_append_drop]
  unfold Pending
  rw [← split,continue_after,here]
  exact tail

theorem checked (ok : Pending f xs ds 0) : (run f initial xs).isSome = true := by
  unfold Pending at ok
  rw [List.drop_zero,checkpoint] at ok
  exact ok

end JsProof.Test262.RegExpSubclass.ForOf.Cuts
