import Test262SmTypedCompareGate

/-!
Resolve sort through the concrete typed prototype. Its completion is unique for every model of comparator execution. The theorem covers the omitted argument as well as explicit undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCompare
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open SmClassEnvironments (throws)
open SmSuperSpread (number)
open SmTypedLoop (Literal Visits Completed drain)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (target targetId callbackId firstId secondId)
open TypedArrayBrands (enter comparatorOK)
open TypedSortGate (entry)
open TypedArrays.Order (Query Allowed Access compareAll InOrder)

open TypedArrayFamily (address projection)
open TypedArrays.Order (order)
open Objects.ArraySort (Keyer)

def lookup :=
  let h := projection .int32 .prototype (.named "sort")
  let k := TypedArrayProperties.propertyKey (.named "sort")
  ∀ cb : Calls Unit, Get cb h (address .prototype .int32) k target 2
    (.normal (.object (entry false).id),h)

theorem inherited : lookup :=
  (TypedArrayStates.inherited_method (TypedSortGate.found false) l cap []).1

-- Sections 23.2.3.29 and 23.1.3.30.1. Validate the empty receiver before
-- selecting the zero-read and zero-write loops. A schedule cannot fetch
-- an imaginary operand from an empty collected list.
def sort {S : Type} (c : Option Expr) (fallback : Access S) (s : S) (qs : List Query) :
    Option (Objects.Completion V × S) := do
  match gate c with
  | some result => pure (result.completion,s)
  | none =>
    let .normal w := TypedArrays.validate env.slots env.load target | none
    guard (w.length = some 0)
    let k := fun _ => none
    let ([],t) ← compareAll k fallback s qs | none
    let [] ← order k [] | none
    pure (.normal target,t)

structure Complete (c : Option Expr) (v : Objects.Completion V) : Prop where
  get : lookup
  invoke : gate c = dispatch (args c)
  endState : ∀ (S : Type) (f : Access S) (s : S) qs, Allowed [] qs →
    sort c f s qs = some (v,s)

def result (bad : Bool) : Objects.Completion V := if bad then .typeError else .normal target

theorem completed (c : Option Expr) : Complete c (result (!accepts c)) := by
  refine ⟨inherited,method _,?_⟩
  intro S f s qs ok
  cases a : accepts c with
  | false => rw [sort,(rejected c a).1];rfl
  | true =>
    obtain ⟨start,valid,count⟩ := reached c a
    rw [sort,start]
    cases unreachable qs ok
    rfl

theorem exact_result {c v} (observed : Complete c v) :
    result (!accepts c) = v := by
  have permitted : Allowed [] [] := fun _ bad => nomatch bad
  let f : Access Unit := fun _ _ => none
  have eq := ((completed c).endState Unit f () [] permitted).symm.trans
    (observed.endState Unit f () [] permitted)
  exact congrArg Prod.fst (Option.some.inj eq)

theorem complete_iff {bad c} : decide ((!accepts c) = bad) = true ↔ Complete c (result bad) := by
  rw [decide_eq_true_eq]
  constructor
  · rintro rfl;exact completed c
  · intro h
    have eq := exact_result h
    cases a : accepts c <;> rw [a] at eq <;> cases bad <;> first | rfl | cases eq

end JsProof.Test262.SmTypedCompare
