import Test262TypedImmutableGateRead
import ObjectTypedImmutableBytes
import Test262TypedSpan
import Test262ForOfResizeCodec
import Test262BigIntConversionCast

/-!
A one-unit decimal literal must convert with both ToNumber and
ToBigInt. The unit gives a candidate integer only. Both operations
and the exact per-element byte encoding are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open ForOf.Resize (scalar conversion)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open DataViews (Bytes zeros)

def digit : Datum → Nat
  | .text [d] => d - 48
  | _ => 10

def usable : Datum → Bool
  | .text [d] =>
    let i := d-48
    decide (48 ≤ d ∧ i < 10 ∧
      NumericText.toNumber [d] = some (.ofNat i) ∧
      BigIntConversion.toBigInt (.primitive (.text [d])) = some (.value (Int.ofNat i)))
  | _ => false

def column (e : Element) (xs : Column) := xs.map (fun x => scalar e (digit x))

inductive Converted (e : Element) : Column → Column → Prop where
  | nil : Converted e [] []
  | cons :
      ((format e).big = true → BigIntConversion.Converted (.primitive x) (.value (Int.ofNat n))) →
      ((format e).big = false → TypedArrayWrite.scalar false x = some (.normal (.number (.ofNat n)))) →
      Converted e xs ys → Converted e (x::xs) (scalar e n::ys)

variable {xs : Column} {x : Datum}

theorem good (ok : usable x = true) :
    digit x < 10 ∧ BigIntConversion.Converted (.primitive x) (.value (Int.ofNat (digit x))) ∧
      TypedArrayWrite.scalar false x = some (.normal (.number (.ofNat (digit x)))) := by
  cases x with
  | text s =>
    cases s with
    | nil => cases ok
    | cons d ds =>
      cases ds with
      | nil =>
        unfold usable at ok
        obtain ⟨_,small,num,big⟩ := of_decide_eq_true ok
        exact ⟨small,BigIntConversion.conversion_iff.mp big,by
          rw [TypedArrayWrite.scalar,num];rfl⟩
      | cons => cases ok
  | _ => cases ok

theorem converted (ok : xs.all usable = true) (e : Element) : Converted e xs (column e xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have d := good ok.1
    exact .cons (fun _ => d.2.1) (fun _ => d.2.2) (ih ok.2)

theorem encodes (ok : xs.all usable = true) (e : Element) :
    (column e xs).all (TypedArrayIndex.exactCell e) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change (TypedArrayIndex.exactCell e (scalar e (digit x)) && _) = _
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih ok.2⟩
    have small := (good ok.1).1
    have fits := ForOf.Resize.exact_at (ForOf.Resize.ten e) small
    rw [Nat.mod_eq_of_lt (Nat.lt_trans small (show 10 < 128 from by decide))] at fits
    have same : TypedArrayIndex.converted e (scalar e (digit x)) = conversion e (digit x) := by
      cases e <;> rfl
    rw [TypedArrayIndex.exactCell,same]
    exact ByteConversions.compare_iff.mpr fits
end JsProof.Test262.TypedImmutableGate
