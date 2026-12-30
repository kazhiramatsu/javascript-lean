import Test262IntlRelativeCtor
import Test262IntlRelativeInput
import Test262IntlLocaleRangeNumbers
import Test262SymbolIdentity
import Test262Reflexivity

/-!
These fast paths retain proofs of actual ToNumber and ToString
executions in the ordinary realm. For the effect-free cases the heap
is unchanged even when conversion needs two method calls.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Relative (Numeric UnitText heap number)
open IntlLocaleRange (codec)
open Intl.Options (ascii)
open Symbols (firstFree)

def operations := Intl.Relative.ops Symbols.Constant.toPrimitive.id codec

theorem tenth_rounded : Decimal.ofParts false 1 (-1) = some tenth := by kernel_rfl

def toNumber : Input → Option Number
  | .datum d => codec.asNumber (.primitive d) >>= fun result =>
    match result with
    | .normal n => some n
    | _ => none
  | .literal .sevenText | .literal .sevenValue => some (.ofNat 7)
  | .literal _ => some .nan

def toText : Input → Option Text
  | .datum d => codec.asText (.primitive d) >>= fun result =>
    match result with
    | .normal s => some s
    | _ => none
  | .literal .empty => some (ascii "[object Object]")
  | _ => none

theorem converted {v : Input} {n} (ok : toNumber v = some n) :
    Numeric operations heap v.value (.normal n,heap) := by
  cases v with
  | datum d =>
    cases a : codec.asNumber (.primitive d) with
    | none => rw [toNumber,a] at ok; cases ok
    | some result =>
      rw [toNumber,a] at ok
      cases result with
      | normal =>
        cases ok
        exact .value (Conversion.Exotic.run_iff.mp (by rfl)) a
      | _ => cases ok
  | literal k =>
    cases k <;> cases ok <;> exact Strings.coerce_iff.mp (by kernel_rfl)

theorem rendered {u : Input} {s} (ok : toText u = some s) :
    UnitText operations heap u.value (.normal s,heap) := by
  cases u with
  | datum d =>
    cases a : codec.asText (.primitive d) with
    | none => rw [toText,a] at ok; cases ok
    | some result =>
      rw [toText,a] at ok
      cases result with
      | normal =>
        cases ok
        exact .value (Conversion.Exotic.run_iff.mp (by rfl)) a
      | _ => cases ok
  | literal k =>
    cases k <;> cases ok
    exact Strings.coerce_iff.mp (by kernel_rfl)

theorem symbol_number (sym : SymbolId) :
    Numeric operations heap (.symbol sym) (.typeError,heap) :=
  Strings.coerce_iff.mp (by rfl)

theorem symbol_text (sym : SymbolId) :
    UnitText operations heap (.symbol sym) (.typeError,heap) :=
  Strings.coerce_iff.mp (by rfl)

end JsProof.Test262.IntlRelative
