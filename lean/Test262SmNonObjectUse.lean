import Test262SmNonObjectStep

/-!
Every parsed literal is primitive by construction, including the well-known symbol. The universal consumer law discharges the full Cartesian product without expanding all pairs in each source certificate. Empty premise lists do not pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmNonObject
open Objects
open Values (Datum)
open GeneratorMeta (V)

def delegate (early : Bool) (x : Literal) : YieldDelegate.Host Unit
  | _,.get 0 .iterator => some (.ok (.object 1),())
  | _,.call .iterator 0 (.object 1) [] => some (.ok (if early then x.value else .object 2),())
  | _,.get 2 .next => some (.ok (.object 3),())
  | _,.call (.method .next) 2 (.object 3) [.primitive .undef] => some (.ok x.value,())
  | _,_ => none

def result (early : Bool) (x : Literal) : YieldDelegate.Receipt Unit :=
  if early then
    ⟨.abrupt (.typeError .iterator),(),
      [⟨.get 0 .iterator,.ok (.object 1)⟩,⟨.call .iterator 0 (.object 1) [],.ok x.value⟩]⟩
  else
    ⟨.abrupt (.typeError (.method .next)),(),
      [⟨.get 0 .iterator,.ok (.object 1)⟩,⟨.call .iterator 0 (.object 1) [],.ok (.object 2)⟩,
       ⟨.get 2 .next,.ok (.object 3)⟩,
       ⟨.call (.method .next) 2 (.object 3) [.undef],.ok x.value⟩]⟩

theorem delegated (early : Bool) (x : Literal) :
    YieldDelegate.Trace (delegate early x) () (.method 0) (result early x) := by
  apply YieldDelegate.transact_iff.mp
  cases early <;> cases x <;> rfl

inductive Consumer where
  | arraySpread | callSpread | forOf | element | rest | arrayFrom
  | keyed (kind : Keyed.Kind)
  | int8 | int8From | yieldStar
  deriving Lean.ToExpr

def Fails (x : Literal) : Consumer → Prop
  | .yieldStar => YieldDelegate.Trace (delegate false x) () (.method 0) (result false x)
  | .keyed k => Keyed.Constructor.run (context k) (operations x) 7 initial (.start (some 0)) =
      some ⟨.advance,.typeError,afterNext⟩
  | .arraySpread | .callSpread | .rest | .int8 | .int8From =>
    ∀ n, Spread.expand (Iteration.operations (operations x) true 0 0) initial (n+1) =
      some ⟨.abrupt .advance (some .typeError),afterNext,[]⟩
  | .element | .forOf | .arrayFrom =>
    Spread.acquire (Iteration.operations (operations x) true 0 0) initial =
      .ready ⟨2,.object 3⟩ afterMethod ∧
    Iteration.step (operations x) true ⟨2,.object 3⟩ afterMethod =
      some (.failed .advance .typeError,afterNext)

theorem rejected (x : Literal) (c : Consumer) : Fails x c := by
  cases c with
  | yieldStar => exact delegated false x
  | keyed k => exact keyed x k
  | arraySpread | callSpread | rest | int8 | int8From => exact spread x
  | element | forOf | arrayFrom => exact ⟨captured x,failed_step x true⟩

inductive Program where
  | returned (xs : List Literal) (checks : List Consumer)
  | iterable (xs : List Literal)
  deriving Lean.ToExpr

def approved : Program → Bool
  | .returned (_::_) (_::_) | .iterable (_::_) => true
  | _ => false

def Runs : Program → Prop
  | .returned xs checks =>
    xs ≠ [] ∧ checks ≠ [] ∧ ∀ x ∈ xs, ∀ c ∈ checks, Fails x c
  | .iterable xs =>
    xs ≠ [] ∧ ∀ x ∈ xs, YieldDelegate.Trace (delegate true x) () (.method 0) (result true x)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | iterable xs =>
    cases xs with
    | nil => exact ⟨fun h => (by cases h),fun h => False.elim (h.1 rfl)⟩
    | cons => exact ⟨fun _ => ⟨List.cons_ne_nil _ _,fun x _ => delegated true x⟩,fun _ => rfl⟩
  | returned xs cs =>
    cases xs with
    | nil => exact ⟨fun h => (by cases h),fun h => False.elim (h.1 rfl)⟩
    | cons =>
      cases cs with
      | nil => exact ⟨fun h => (by cases h),fun h => False.elim (h.2.1 rfl)⟩
      | cons =>
        exact ⟨fun _ => ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,fun x _ c _ => rejected x c⟩,
          fun _ => rfl⟩

end JsProof.Test262.SmNonObject
