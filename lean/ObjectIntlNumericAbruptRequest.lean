import ObjectIntlLocaleCases
import ObjectIntlDigitsLiteral
import ObjectIntlTestStringSelection
import ObjectIntlNumberUnitCompletion

/-!
The two NumberFormat call sites and String locale comparison share the same locale failures. For invalid options, each service has its own supported rows. Errors are categorized by their Constructor rather than by message text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
open Values (Text)
open Options (ascii)
open Locales (text)

inductive Family where
  | number | bigint | string
  deriving Lean.ToExpr, Repr, DecidableEq

def Family.owner : Family → Service
  | .number | .bigint => .number
  | .string => .collator

def Family.receiver : Family → Value
  | .number => .primitive (.number .posZero)
  | .bigint => .primitive (.big 0)
  | .string => text []

inductive BadLocale where
  | null | nan | short | underscore
  deriving Lean.ToExpr, Repr, DecidableEq

def BadLocale.subject : BadLocale → Locales.Input
  | .null => .nullValue
  | .nan => .element (.primitive (.number .nan))
  | .short => .singleton (ascii "i")
  | .underscore => .singleton (ascii "de_DE")

inductive BadOption where
  | matcher | style | missing | money | significant | usage | sensitivity
  deriving Lean.ToExpr, Repr, DecidableEq

def invalid := text (ascii "invalid")
def code : Text := [223,80]
def last : Value := .primitive (.number .negInfinity)

def BadOption.entries : BadOption → Digits.Access.Entries
  | .matcher => [("localeMatcher",.primitive .null)]
  | .style => [("style",invalid)]
  | .missing => [("style",text (ascii "currency"))]
  | .money => [("style",text (ascii "currency")),("currency",text code)]
  | .significant => [("maximumSignificantDigits",last)]
  | .usage => [("usage",invalid)]
  | .sensitivity => [("sensitivity",invalid)]

def BadOption.bag (x : BadOption) := Digits.Access.literal x.entries

inductive Request where
  | locale (row : BadLocale)
  | options (row : BadOption)
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Error where
  | type | range
  deriving Lean.ToExpr, Repr, DecidableEq

def Request.error : Request → Error
  | .locale .null | .locale .nan | .options .missing => .type
  | _ => .range

def Error.locale : Error → Locales.Error
  | .type => .type
  | .range => .range

def localeRows : List BadLocale := [.null,.nan,.short,.underscore]
def optionRows : Service → List BadOption
  | .number => [.matcher,.style,.missing,.money,.significant]
  | .collator => [.matcher,.usage,.sensitivity]
  | _ => []

def schedule (f : Family) := localeRows.map Request.locale ++ (optionRows f.owner).map Request.options

theorem failed (b : BadLocale) :
    Locales.Fails b.subject (Request.locale b).error.locale := by
  apply Locales.Input.checked
  cases b <;> rfl

end JsProof.Objects.Intl.NumericAbrupt
