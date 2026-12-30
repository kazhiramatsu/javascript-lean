import Test262IntlLanguageIdProgram
import Test262IntlLocaleRangeNumbers

/-!
The supported numeric option's decimal conversion is a checked
round-trip through NumberText. Source comparisons only succeed with the
expected tag, and RangeError trials must preserve the cause and order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageId
open Values Objects


open Intl.LanguageId (Trial Input Expected)
open Intl.Options (ascii)
open IntlLocaleRange (codec)

theorem numeric_label : Input.code.message codec = some (.normal (ascii "554")) := by
  kernel_rfl

def writable (x : Input) :=
  match x.message codec with
  | some (.normal _) => true
  | _ => false

def canLabel (x : Input) :=
  ∃ t, Strings.Coerced (x.ops codec) Intl.Preference.base x.value .string codec.asText
    (.normal t,Intl.Preference.base)

theorem label {x} (ok : writable x = true) : canLabel x := by
  rw [writable] at ok
  split at ok
  next t got => exact ⟨t,Input.coerced got⟩
  next => cases ok

def check (r : Trial) := r.check codec && writable r.x

inductive Complete : List Trial → Prop where
  | nil : Complete []
  | cons : r.Proved codec → canLabel r.x → Complete rs → Complete (r::rs)

theorem complete {rs} (ok : List.all rs check = true) : Complete rs := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,check,Bool.and_eq_true] at ok
    exact .cons (Trial.proved ok.1.1) (label ok.1.2) (ih ok.2)

def verify (p : Program) :=
  decide (p.rows.length = p.count) && p.rows.all check

def Passed (p : Program) := p.rows.length = p.count ∧ Complete p.rows

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,complete ok.2⟩

end JsProof.Test262.IntlLanguageId
