import Test262RegExpModifier

/-! A checkpoint contains only a newly allocated heap suffix and
a newly installed prefix of flag slots. A proposal has no authority.
The kernel must separately verify the exact post-state of each whole
case under the original execute function. The final result is the
original check, including all later mutations and allocated arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifierParts
open Objects
open StringFlags (Realm)
open RegExpModifier (initial Program execute continue_after)

structure Delta where
  nodes : List Object
  slots : List (ObjectId × Values.Text)
  deriving Lean.ToExpr

def extend (r : Realm) (d : Delta) : Realm :=
  ⟨{r.heap with nodes := r.heap.nodes ++ d.nodes},
    {r.scope with slots := d.slots ++ r.scope.slots}⟩

def checkpoint (ds : List Delta) (n : Nat) :=
  (ds.take n).foldl extend initial

def Pending (xs : RegExpModifier.Program) (ds : List Delta) (n : Nat) :=
  (execute (checkpoint ds n) (xs.drop n)).isSome = true

def Step (xs : RegExpModifier.Program) (ds : List Delta) (n : Nat) :=
  execute (checkpoint ds n) ((xs.drop n).take 1) = some (checkpoint ds (n+1))

theorem unique {xs : RegExpModifier.Program} {ds es : List Delta} {n : Nat}
    (same : checkpoint ds n = checkpoint es n)
    (left : Step xs ds n) (right : Step xs es n) :
    checkpoint ds (n+1) = checkpoint es (n+1) := by
  rw [Step,same] at left
  exact Option.some.inj (left.symm.trans right)

theorem split_one (xs : RegExpModifier.Program) (n : Nat) :
    (xs.drop n).take 1 ++ xs.drop (n+1) = xs.drop n := by
  rw [← List.drop_drop, List.take_append_drop]

theorem resume {xs : RegExpModifier.Program} {ds : List Delta} {n : Nat}
    (step : Step xs ds n) (tail : Pending xs ds (n+1)) : Pending xs ds n := by
  unfold Pending
  rw [← split_one xs n,continue_after step]
  exact tail

theorem done {xs : RegExpModifier.Program} {ds : List Delta} {n : Nat}
    (empty : xs.drop n = []) : Pending xs ds n := by
  rw [Pending,empty];rfl

theorem checked {xs : RegExpModifier.Program} {ds : List Delta} (valid : Pending xs ds 0) :
    RegExpModifier.check xs = true := valid

end JsProof.Test262.RegExpModifierParts
