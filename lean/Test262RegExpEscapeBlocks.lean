import Test262RegExpModifierSlices
import Test262RegExpEscape

/-! Semicolon-delimited slices and checked const-environment updates.
Only the new bindings need reification. Every execution uses all prior
bindings and the original checks from RegExpEscape.run. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts
open RegExpEscape (Env run)
open RegExpModifierParts (Slice Covered)

structure Block where
  source : Slice
  body : RegExpEscape.Program
  added : Env
  deriving Lean.ToExpr

def Block.next (b : Block) (e : Env) := b.added ++ e
def Block.Valid (b : Block) (e : Env) :=
  b.source.Valid ∧ run e b.body = some (b.next e)

inductive Chain : Nat → Env → List Block → Prop where
  | empty : Chain n e []
  | next {b : Block} : n = b.source.start → b.Valid e →
      Chain (b.source.start + b.source.width) (b.next e) bs → Chain n e (b :: bs)

def program : List Block → RegExpEscape.Program
  | [] => []
  | b :: bs => b.body ++ program bs

def final (e : Env) : List Block → Env
  | [] => e
  | b :: bs => final (b.next e) bs

theorem after (step : run e xs = some t) (ys : RegExpEscape.Program) :
    run e (xs ++ ys) = run t ys := by
  induction xs generalizing e with
  | nil => cases step;rfl
  | cons x xs ih =>
    obtain ⟨u,first,more⟩ := Objects.Assign.bind_some_iff.mp step
    rw [List.cons_append,run,first]
    exact ih more

theorem Chain.covered (proof : Chain n e bs) : Covered n (bs.map Block.source) := by
  induction proof with
  | empty => exact .nil
  | next off part _ ih => exact .next off part.1 ih

theorem Chain.exact (proof : Chain n e bs) : run e (program bs) = some (final e bs) := by
  induction proof with
  | empty => rfl
  | next _ part _ ih => rw [program,after part.2];exact ih

theorem same_program (proof : Chain 0 [] bs) : RegExpEscape.check (program bs) = true := by
  rw [RegExpEscape.check,proof.exact];rfl

theorem unique {x y : Block} (input : x.body = y.body) (a : x.Valid e) (b : y.Valid e) :
    x.next e = y.next e := by
  have left := a.2
  rw [input] at left
  exact Option.some.inj (left.symm.trans b.2)

end JsProof.Test262.RegExpEscapeParts
