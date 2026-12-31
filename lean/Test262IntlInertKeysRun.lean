import Test262IntlInertKeysRead
import ObjectDateCanonical
import Test262IntlPlainNumberInput
import ObjectIntlInertKeysCompare
import ObjectIntlBoundFieldsPair

/-!
The same argument is evaluated once. A nonempty numeric input must
admit a checked shortest representation. Date.parse is restricted
to UTC date-time syntax with a finite integral-millisecond result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInertKeys
open Values Objects


open Intl
open Intl.InertKeys (Valid valid active)
open Dates

def argument (date : Bool) (raw : Text) : Bool :=
  if date then
    match Canonical.parse raw with
    | some (.finite _) => true
    | _ => false
  else (IntlPlainNumber.literal ⟨false,raw⟩).isSome

def Argument (date : Bool) (raw : Text) : Prop :=
  if date then
    ∃ ms : Int, Canonical.Parsed raw (.finite ms) ∧
      TimeClip.Clips (Canonical.number (.finite ms)) (.finite ms)
  else ∃ x, IntlPlainNumber.FromLiteral ⟨false,raw⟩ x

theorem ready {date raw} (ok : argument date raw = true) : Argument date raw := by
  cases date with
  | false =>
    cases eq : IntlPlainNumber.literal ⟨false,raw⟩ with
    | none => rw [argument,ite_eq_right (by decide),eq] at ok;cases ok
    | some n => exact ⟨_,IntlPlainNumber.converted eq⟩
  | true =>
    rw [argument,ite_eq_left rfl] at ok
    cases eq : Canonical.parse raw with
    | none => rw [eq] at ok;cases ok
    | some e =>
      cases e with
      | invalid => rw [eq] at ok;cases ok
      | finite n =>
        have stamp := Canonical.parsed eq
        exact ⟨n,stamp,stamp.clipped⟩

def verify (date : Bool) (p : Program) :=
  decide (date = p.date) && argument date p.raw && active p.locales p.table

structure Passed (date : Bool) (p : Program) : Prop where
  method : date = p.date
  input : Argument date p.raw
  boundFormat : ∀ proto fn h, BoundFields.Pair (if date then .date else .number) proto fn h
  iterations : Valid date p.locales p.table

theorem verified {date p} (ok : verify date p = true) : Passed date p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ready ok.1.2,BoundFields.independent _,valid date ok.2⟩

end JsProof.Test262.IntlInertKeys
