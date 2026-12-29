import Test262BinaryEquality
import Test262SymbolData
import ObjectBoxingLaws
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §§7.2.13–14. Equality on two same-type identities reaches no user conversion hook. The strict and abstract comparison branches preserve this distinction from mixed primitive/object comparisons. Negated forms complement the same answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityIdentity
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object SymbolId)
open AnnexProperty (allowed permit)

structure Operator where
  strict : Bool
  negative : Bool
  deriving Lean.ToExpr

def Operator.answer (op : Operator) (i j : Nat) := decide (i = j) != op.negative

inductive Evaluates (op : Operator) (a b : V) (result : Bool) : Prop where
  | strict : op.strict = true →
      (ObjectBox.strict a b != op.negative) = result → Evaluates op a b result
  | abstract : op.strict = false → (∀ h, BinaryScript.loose h op.negative a b =
      some (.normal (flag result),h)) → Evaluates op a b result

theorem strict_object (i j : ObjectId) :
    ObjectBox.strict (.object i) (.object j) = decide (i = j) := by
  change decide (Objects.Value.object i = .object j) = _
  by_cases eq : i = j
  · rw [decide_eq_true (congrArg Objects.Value.object eq),decide_eq_true eq]
  · have ne : (Objects.Value.object i) ≠ .object j := fun hit => eq (Objects.Value.object.inj hit)
    rw [decide_eq_false ne,decide_eq_false eq]

theorem strict_symbol (i j : SymbolId) :
    ObjectBox.strict (.symbol i) (.symbol j) = decide (i = j) := by
  change decide (Objects.Value.symbol i = .symbol j) = _
  by_cases eq : i = j
  · rw [decide_eq_true (congrArg Objects.Value.symbol eq),decide_eq_true eq]
  · have ne : (Objects.Value.symbol i) ≠ .symbol j := fun hit => eq (Objects.Value.symbol.inj hit)
    rw [decide_eq_false ne,decide_eq_false eq]

theorem same_object (op : Operator) (i j : ObjectId) :
    Evaluates op (.object i) (.object j) (op.answer i j) := by
  cases yes : op.strict with
  | true => exact .strict yes (congrArg (fun b => b != op.negative) (strict_object i j))
  | false => exact .abstract yes (fun h => BinaryScript.identity h i j _)

theorem same_symbol (op : Operator) (i j : SymbolId) :
    Evaluates op (.symbol i) (.symbol j) (op.answer i j) := by
  cases yes : op.strict with
  | true => exact .strict yes (congrArg (fun b => b != op.negative) (strict_symbol i j))
  | false =>
    apply Evaluates.abstract yes
    intro h
    change some (Objects.Completion.normal (flag (ObjectBox.strict (.symbol i) (.symbol j) != op.negative)),h) = _
    rw [strict_symbol]; rfl

theorem Evaluates.unique (a : Evaluates op x y first) (b : Evaluates op x y second) :
    first = second := by
  cases a with
  | strict yes left =>
    cases b with
    | strict _ right => exact left.symm.trans right
    | abstract no _ => cases yes.symm.trans no
  | abstract no left =>
    cases b with
    | strict yes _ => cases no.symm.trans yes
    | abstract _ right =>
      have eq := (left BinaryScript.initial).symm.trans (right BinaryScript.initial)
      cases eq
      rfl

theorem object_iff : Evaluates op (.object i) (.object j) b ↔ op.answer i j = b :=
  ⟨fun ok => (same_object op i j).unique ok,fun eq => eq ▸ same_object op i j⟩

theorem symbol_iff : Evaluates op (.symbol i) (.symbol j) b ↔ op.answer i j = b :=
  ⟨fun ok => (same_symbol op i j).unique ok,fun eq => eq ▸ same_symbol op i j⟩

theorem distinct (op : Operator) (fresh : i ≠ j) : op.answer i j = op.negative := by
  rw [Operator.answer,decide_eq_false fresh]
  cases op.negative <;> rfl

theorem alias (op : Operator) (i : Nat) : op.answer i i = !op.negative := by
  rw [Operator.answer,decide_eq_true rfl]
  cases op.negative <;> rfl

end JsProof.Test262.EqualityIdentity
