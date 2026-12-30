import Test262IntlRelativeRejectRead
import Test262IntlRelativeRejectProof
import ObjectIntlChoicePair
import Test262SymbolPool

/-!
All admitted inputs are checked. The pair iterator projection also
requires the close after two destructuring reads. Index-dependent row
identities do not leak into the individual primitive conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Relative (heap rangeProto receiver raise)
open Intl.Options.Trials (materialized)
open Intl.Options.Choice (Pair pair)
open Symbols (firstFree)

def identities {α : Type} : Nat → List α → List V
  | _,[] => []
  | n,_::xs => .object n::identities (n+1) xs

theorem count {α : Type} (n : Nat) (xs : List α) : (identities n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih (n+1))

structure FreshSymbol : Prop where
  reserve : Symbols.reserve (.localId 0 none) [] = (firstFree,[.localId 0 none])
  distinct : ∀ w : Symbols.Constant, w.id ≠ firstFree

theorem freshSymbol : FreshSymbol :=
  ⟨rfl,fun w => Symbols.fresh_distinct w _ (Nat.le_refl _)⟩

def check : Case → Bool
  | .symbol => true
  | .unit xs _ => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all invalid
  | .nonfinite xs => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) &&
      xs.all (fun row => nonfinite row.1)

def Observed (m : Method) : Case → Prop
  | .symbol => FreshSymbol ∧ Execution m (.symbol firstFree) seconds (.typeError,heap)
  | .unit xs other =>
      xs.isEmpty = false ∧ (∀ sym, Intl.Options.Trials.Input sym (xs.map Input.value)) ∧
      (∀ x ∈ xs, BadUnit m x) ∧ FreshSymbol ∧
      Execution other zero (.symbol firstFree) (.typeError,heap)
  | .nonfinite xs =>
      xs.isEmpty = false ∧ (∀ sym, Intl.Options.Trials.Input sym (identities 16 xs)) ∧
      (∀ row ∈ xs, (∀ sym, Pair sym row.1.value (.primitive (.text row.2))) ∧ BadValue m row.1)

theorem observed (m : Method) {c : Case} (ok : check c = true) : Observed m c := by
  cases c with
  | symbol => exact And.intro freshSymbol (valueSymbol m _)
  | unit xs other =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1.1,fun sym => materialized sym _ ?_,
      fun x mem => badUnit m ((Values.checked_all _ _).mp ok.2 x mem),
      freshSymbol,unitSymbol other .posZero _⟩
    rw [List.length_map]; exact ok.1.2
  | nonfinite xs =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1.1,fun sym => materialized sym _ ?_,fun row mem =>
      ⟨fun sym => pair sym _ _,badValue m ((Values.checked_all _ _).mp ok.2 row mem)⟩⟩
    rw [count]; exact ok.1.2

def verify (p : Program) := check p.test

structure Passed (p : Program) : Prop where
  ctor : Created
  probed : Available p.probe
  error : heap.node heap.nodes.length = none ∧
    (raise rangeProto heap).2.node heap.nodes.length = some {prototype:=some rangeProto}
  calls : Observed p.invoked p.test

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨created,available p.probe,Intl.Relative.fresh_error ..,observed p.invoked ok⟩

end JsProof.Test262.IntlRelative
