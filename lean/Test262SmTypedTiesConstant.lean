import Test262NumberGlobalsMemory
import Test262ArrayStep
import Test262TypedSortPlan
import ObjectTypedSortSchedule
import Test262SmTypedBridgeCompare

/-!
An explicit NaN result after ToNumber compares as positive zero. Compare both argument orders on every finite query sequence and derive stable order from the original occurrence indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedTies
open Objects
open Values (Number Datum)
open GeneratorMeta (num V unpack repack guarded)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open TypedArrays.Order (Allowed Query Access compareAll InOrder)
open ByteConversions (Column atIndex)
open DataViews (Admits History Update)
open TypedArrayStates (target)

open NumberGlobals (initial Load load)

inductive Body where
  | zero | nan
  deriving Lean.ToExpr, DecidableEq

def result : Body → Number
  | .zero => .ofNat 0
  | .nan => .nan

/-- An arrow does not bind this or arguments and returns its expression
even when invoked with two actual arguments. -/
def invoke (b : Body) (_this : V) (_args : List V) (h : NumberGlobals.Store) :
    Outcome Unit V := (.normal (.primitive (.number (result b))),h)

def compared (b : Body) (x y : V) : Option Number := do
  let (.normal (.primitive d),_) := invoke b .undef [x,y] initial | none
  let n ← ArrayScripts.primitiveNumber d
  pure (if n.isNaN then .ofNat 0 else n)

def rank := TypedSort.Comparator.keyer .int32 .zero

structure Compared (b : Body) (q : Query) : Prop where
  global : b = .nan → ∀ call, Load call initial (.global .nan) (.primitive (.number (result b)))
  actual : invoke b .undef [q.1,q.2] initial = (.normal (.primitive (.number (result b))),initial)
  converted : ArrayScripts.primitiveNumber (.number (result b)) = some (result b)
  normalized : compared b q.1 q.2 = some (.ofNat 0)
  other : compared b q.2 q.1 = some (.ofNat 0)
  agrees : ∀ (S : Type) (f : Access S) (seed : S),
    TypedArrays.Order.check rank f seed q = some (true,seed)

theorem tied (b : Body) (q : Query) : Compared b q := by
  refine ⟨?_,rfl,rfl,?_,?_,fun _ _ _ => rfl⟩
  · intro eq call
    cases eq
    exact load _ _
  · cases b <;> rfl
  · cases b <;> rfl

theorem schedules (b : Body) (qs : List Query) :
    (∀ q ∈ qs, Compared b q) ∧
      (∀ (S : Type) (f : Access S) (seed : S),
        compareAll rank f seed qs = some (List.replicate qs.length true,seed)) := by
  refine ⟨fun _ _ => tied _ _,?_⟩
  intro S f seed
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    rw [compareAll,(tied b q).agrees S f seed,List.length_cons,List.replicate_succ]
    exact repack rfl (repack ih rfl)

/-- Every occurrence keeps its position, even when inputs repeat. -/
theorem unchanged (xs : Column) : InOrder rank xs xs := by
  obtain ⟨entries,built⟩ := TypedArrays.Order.stamped
    (k:=rank) (xs:=xs) (fun _ _ => ⟨.numeric 0,rfl⟩) 0
  obtain ⟨same,earlier,keys⟩ := ArraySort.decorated built
  refine ⟨entries,entries,built,⟨List.Perm.refl _,?_⟩,same⟩
  refine earlier.imp_of_mem ?_
  intro x y hx hy h
  have one : ArraySort.SortKey.numeric 0 = x.key := Option.some.inj (keys _ hx).2
  have two : ArraySort.SortKey.numeric 0 = y.key := Option.some.inj (keys _ hy).2
  refine ⟨?_,fun _ => h⟩
  rw [← one,← two]
  rfl

theorem all_equal (xs ys : Column) (any : InOrder rank xs ys) : ys = xs :=
  TypedArrays.Order.InOrder.unique any (unchanged xs)

end JsProof.Test262.SmTypedTies
