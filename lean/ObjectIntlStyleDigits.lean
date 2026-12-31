import ObjectIntlFormatRequest
import ObjectIntlCompactProfile
import ObjectIntlCatalog
import ObjectIntlDigitsRules

/-!
ECMA-402 (2026) §§16.1.1–2 and 16.5.1. Isolate the only call
to CurrencyDigits and leave its nonnegative result completely arbitrary.
Only standard notation requests the currency precision. Compact notation
with neither significant nor fraction options enters its own branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StyleDigits
open Values (Text)
open Options (ascii)
open Format (primitive)
open Digits (Limits Parts)
open Digits.Access (Entries peek literal read)

inductive Notation where
  | omitted | scientific | engineering | compact
  deriving Repr, DecidableEq, Lean.ToExpr

def Notation.label : Notation → String
  | .omitted => "standard"
  | .scientific => "scientific"
  | .engineering => "engineering"
  | .compact => "compact"

def valueOfNotation (n : Notation) : Value :=
  if n = .omitted then .undef else primitive n.label

def options (n : Notation) (code : Text) : Entries :=
  let first := [("style",primitive "currency"),("currency",Locales.text code)]
  if n = .omitted then first else first ++ [("notation",valueOfNotation n)]

def bag (n : Notation) (code : Text) := literal (options n code)

abbrev CurrencyDigits := Text → Nat
def defaults (d : CurrencyDigits) (n : Notation) (code : Text) : Limits :=
  if n = .omitted then .currency (d code) else .decimal

def compute (a : Digits.Input) (n : Notation) (limits : Limits) : Option Parts :=
  if n = .compact then
    if a.priority = .auto ∧ a.increment = none then
      Compact.choose a.hasSD (a.low.isSome || a.high.isSome)
    else none
  else (Digits.check a limits).toOption

def parts (d : CurrencyDigits) (n : Notation) (code : Text) :=
  if n = .compact then Compact.slots
  else ({ } : Digits.Input).parts (defaults d n code)

def result (d : CurrencyDigits) (n : Notation) (code : Text) : Limits :=
  if n = .compact then ⟨0,0⟩ else defaults d n code

structure Initialized (d : CurrencyDigits) (n : Notation) (code : Text) : Prop where
  valid : Catalogue.currency code = true
  money : peek (bag n code) "style" = primitive "currency"
  codeValue : peek (bag n code) "currency" = Locales.text code
  notationValue : peek (bag n code) "notation" = valueOfNotation n
  read : Digits.Access.Read (bag n code) {}
  compact : n = .compact → Compact.choose false false = some (parts d n code)
  ordinary : n ≠ .compact → Digits.Evaluated {} (defaults d n code) (.ok (parts d n code))
  computed : compute {} n (defaults d n code) = some (parts d n code)
  fraction : (parts d n code).fraction = some (result d n code)

theorem extracted (n : Notation) (code : Text) : read (bag n code) = some {} := by
  cases n <;> rfl

theorem initialized (d : CurrencyDigits) (n : Notation) {code : Text}
    (valid : Catalogue.currency code = true) : Initialized d n code := by
  refine ⟨valid,?_,?_,?_,Digits.Access.interpreted (extracted _ _),?_,?_,?_,?_⟩
  · cases n <;> rfl
  · cases n <;> rfl
  · cases n <;> rfl
  · rintro rfl; exact Compact.selected.mpr ⟨rfl,rfl⟩
  · intro no
    apply Digits.evaluated
    cases n <;> first | rfl | exact False.elim (no rfl)
  · cases n <;> rfl
  · cases n <;> rfl

def upper (n : Notation) := if n = .compact then 0 else 3

theorem nonstandard (d : CurrencyDigits) {n : Notation} (used : n ≠ .omitted)
    (code : Text) : result d n code = ⟨0,upper n⟩ := by
  cases n <;> first | rfl | exact False.elim (used rfl)

theorem standard (d : CurrencyDigits) (code : Text) :
    (result d .omitted code).low = (result d .omitted code).high := rfl

end JsProof.Objects.Intl.StyleDigits
