import Test262ForInEvalLaws

/-!
The caller either declares ind itself or leaves it to a direct
eval with var ind. Strict eval in the latter case creates a fresh local
variable environment. Every loop iteration resolves the same cell and
the caller can observe the last value precisely in the other cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (Atom num)
open ForInReturn (Trace Body Outcome)

inductive Cells where
  | caller (value : Option Text)
  | nested (value : Option Text)
  deriving DecidableEq

def initial (strict declares : Bool) :=
  if strict && declares then Cells.nested none else Cells.caller none

def Cells.write (ctx : Cells) (k : Text) : Cells :=
  match ctx with
  | .caller _ => .caller (some k)
  | .nested _ => .nested (some k)

def Cells.read : Cells → Option Text
  | .caller x | .nested x => x

def Cells.outer : Cells → Option (Option Text)
  | .caller x => some x
  | .nested _ => none

theorem assigned (ctx : Cells) (k : Text) :
    (ctx.write k).read = some k ∧ (ctx.write k).outer.isSome = ctx.outer.isSome := by
  cases ctx <;> exact ⟨rfl,rfl⟩

def writes (ctx : Cells) (ks : List Text) := ks.foldl Cells.write ctx

theorem last (ctx : Cells) (earlier : List Text) (k : Text) :
    writes ctx (earlier ++ [k]) = ctx.write k := by
  induction earlier generalizing ctx with
  | nil => rfl
  | cons first tail ih =>
    change writes (ctx.write first) (tail ++ [k]) = ctx.write k
    rw [ih]
    cases ctx <;> rfl

def survives (strict declares : Bool) (idx : Option Text) :=
  if strict && declares then none else some idx

theorem replay_bindings {id named labels n prior h c out}
    (w : Trace (visit id named) labels n prior h c out) (ran : out.keys ≠ [])
    (strict declares : Bool) :
    (writes (initial strict declares) out.keys).read = out.heap.extra.index ∧
    (writes (initial strict declares) out.keys).outer =
      survives strict declares out.heap.extra.index := by
  obtain ⟨_,_,_,earlier,k,keys,hit⟩ := nonempty w ran
  rw [keys,hit,last]
  cases strict <;> cases declares <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.ForInEval
