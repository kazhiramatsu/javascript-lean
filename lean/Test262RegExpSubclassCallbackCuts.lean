import Test262RegExpSubclassCallbackLoop

/-! Reuse the event replay rule with the projected String constructor
and Array.prototype.push present from the start. Both modes are
checked separately. A stale log or overwritten earlier node is
visible in the complete state comparison. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback
open RegExpSubclass (Scene)
open RegExpSubclass.ForOf (run)
open RegExpSubclass.ForOf.Cuts (Delta continue_after)

def checkpoint (ds : List Delta) : Nat → Scene
  | 0 => initial
  | n+1 =>
    match ds.drop n with
    | [] => initial
    | d :: _ =>
      let nodes := initial.heap.nodes ++ (ds.take (n+1)).flatMap Delta.nodes
      ⟨⟨nodes,d.extra⟩,d.source,d.kind,d.index⟩

variable {strict : Bool} {p : Program} {ds : List Delta}

def Step (strict : Bool) (p : Program) (ds : List Delta) (n : Nat) :=
  run (call strict p.thrown) (checkpoint ds n) (((plan p).drop n).take 1) =
    some (checkpoint ds (n+1))

def Pending (strict : Bool) (p : Program) (ds : List Delta) (n : Nat) :=
  (run (call strict p.thrown) (checkpoint ds n) ((plan p).drop n)).isSome = true

theorem resume (here : Step strict p ds n) (tail : Pending strict p ds (n+1)) :
    Pending strict p ds n := by
  have split : ((plan p).drop n).take 1 ++ (plan p).drop (n+1) = (plan p).drop n := by
    rw [← List.drop_drop,List.take_append_drop]
  unfold Pending
  rw [← split,continue_after,here]
  exact tail

theorem checked (valid : admissible p = true) (ok : Pending strict p ds 0) :
    checkMode strict p = true := by
  unfold Pending at ok
  rw [List.drop_zero,checkpoint] at ok
  exact Bool.and_eq_true_iff.mpr ⟨valid,ok⟩

end JsProof.Test262.RegExpSubclassCallback
