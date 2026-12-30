import ObjectIntlCanonicalTag
import ObjectIntlDigitsLiteral
import ObjectIntlLocaleList

/-!
Closed locale requests and primitive NumberFormat options for
comparisons across calls. No particular locale fallback or currency
fraction count is fixed. All currency requests explicitly ask for a
symbol. The digit route uses SetNumberFormatDigitOptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
set_option exponentiation.threshold 4096
open Values (Text Number)
open Options (ascii field)
open Digits.Access (literal peek)

inductive Locale where
  | ambient | de | thai | en | japanese | arabic
  deriving Repr, DecidableEq, Lean.ToExpr

def Locale.tag : Locale → Option Text
  | .ambient => none
  | .de => some (ascii "de")
  | .thai => some (ascii "th-u-nu-thai")
  | .en => some (ascii "en")
  | .japanese => some (ascii "ja-u-nu-jpanfin")
  | .arabic => some (ascii "ar-u-nu-arab")

def Locale.base : Locale → Text
  | .ambient => []
  | .de => ascii "de"
  | .thai => ascii "th"
  | .en => ascii "en"
  | .japanese => ascii "ja"
  | .arabic => ascii "ar"

def Locale.keyword : Locale → Option Text
  | .thai => some (ascii "thai")
  | .japanese => some (ascii "jpanfin")
  | .arabic => some (ascii "arab")
  | _ => none

def Locale.tail (l : Locale) := match l.keyword with
  | none => []
  | some nu => [ascii "u",ascii "nu",nu]

structure Parsed (l : Locale) (s : Text) : Prop where
  canonical : Canonical.normalized s = s
  envelope : Language.Necessary s
  split : Language.parts s = (l.base,l.tail)
  safe : Text.Representable s
  primary : Language.language l.base = true

theorem parsed {l s} (hit : Locale.tag l = some s) : Parsed l s := by
  cases l <;> cases hit <;>
    exact ⟨rfl,Canonical.envelope rfl,rfl,Strings.allowed_iff.mp rfl,rfl⟩

inductive Money where
  | euro | dinar | franc | fund
  deriving Repr, DecidableEq, Lean.ToExpr

def Money.name : Money → String
  | .euro => "EUR"
  | .dinar => "IQD"
  | .franc => "KMF"
  | .fund => "CLF"

inductive Choice where
  | omitted | percent | currency (c : Money) | fixed
  deriving Repr, DecidableEq, Lean.ToExpr

def primitive (s : String) := Value.primitive (.text (ascii s))
def natural (n : Nat) := Value.primitive (.number (.ofNat n))

def Choice.members : Choice → Digits.Access.Entries
  | .omitted => []
  | .percent => [("style",primitive "percent")]
  | .currency c => [("style",primitive "currency"),("currency",primitive c.name),
      ("currencyDisplay",primitive "symbol")]
  | .fixed => [("useGrouping",.primitive (.flag false)),("minimumIntegerDigits",natural 3),
      ("minimumFractionDigits",natural 1),("maximumFractionDigits",natural 3)]

def Choice.bag (q : Choice) := literal q.members

def Choice.digits : Choice → Digits.Input
  | .fixed => {low:=some (.ofNat 1),high:=some (.ofNat 3)}
  | _ => {}

def Choice.defaultLimits (width : Money → Nat) : Choice → Digits.Limits
  | .currency c => .currency (width c)
  | .percent => ⟨0,0⟩
  | _ => .decimal

def Choice.parts (width : Money → Nat) (q : Choice) := q.digits.parts (defaultLimits width q)

structure Checked (width : Money → Nat) (q : Choice) : Prop where
  read : Digits.Access.Read q.bag q.digits
  checked : Digits.check q.digits (Choice.defaultLimits width q) = .ok (Choice.parts width q)
  currency : ∀ c, q = .currency c →
    peek q.bag "style" = primitive "currency" ∧ peek q.bag "currency" = primitive c.name ∧
    peek q.bag "currencyDisplay" = primitive "symbol"
  percent : q = .percent → peek q.bag "style" = primitive "percent"
  fixed : q = .fixed → peek q.bag "minimumIntegerDigits" = natural 3 ∧
    peek q.bag "useGrouping" = .primitive (.flag false)

theorem checked (width : Money → Nat) (q : Choice) : Checked width q := by
  refine ⟨Digits.Access.interpreted ?_,?_,?_,?_,?_⟩
  · cases q <;> rfl
  · cases q <;> rfl
  · rintro c rfl;exact ⟨rfl,rfl,rfl⟩
  · rintro rfl;rfl
  · rintro rfl;exact ⟨rfl,rfl⟩

structure Request where
  locales : Locale
  options : Choice
  deriving Lean.ToExpr, Repr, DecidableEq

end JsProof.Objects.Intl.Format
