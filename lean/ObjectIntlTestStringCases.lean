import ObjectIntlOptionsProjectedFields
import ObjectIntlDigitsLiteral

/-!
The string branch of testIntl.js testOption. The sample lists in the
harness are independent of the full lists accepted by GetOption. In
particular, currencyDisplay accepts narrowSymbol and style accepts unit
when the remaining option constraints are satisfied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestString
open Values (Text)
open Options (ascii Decision)
open Options.Choice (textValue)
open OptionsProjected (Field)

inductive LocaleOwner where
  | collator | date | number | duration
  deriving Repr, Lean.ToExpr, DecidableEq

def LocaleOwner.service : LocaleOwner → Service
  | .collator => .collator
  | .date => .dateTime
  | .number => .number
  | .duration => .duration

inductive Site where
  | locale (owner : LocaleOwner) | sensitivity | usage | formatMatcher
  | currencyDisplay (visible : Bool) | priority | style
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.owner : Site → Service
  | .locale k => k.service
  | .usage | .sensitivity => .collator
  | .formatMatcher => .dateTime
  | _ => .number

def Site.key : Site → String
  | .locale _ => "localeMatcher"
  | .usage => "usage"
  | .sensitivity => "sensitivity"
  | .formatMatcher => "formatMatcher"
  | .currencyDisplay _ => "currencyDisplay"
  | .priority => "roundingPriority"
  | .style => "style"

def Site.noReturn : Site → Bool
  | .locale _ | .formatMatcher | .currencyDisplay false => true
  | _ => false

def Site.extra : Site → Bool
  | .style | .currencyDisplay true => true
  | _ => false

def Site.first : Site → String
  | .locale _ => "lookup"
  | .usage => "sort"
  | .sensitivity => "base"
  | .formatMatcher => "basic"
  | .currencyDisplay _ => "code"
  | .priority => "auto"
  | .style => "decimal"

def Site.other : Site → List String
  | .locale _ | .formatMatcher => ["best fit"]
  | .usage => ["search"]
  | .sensitivity => ["accent","case","variant"]
  | .currencyDisplay _ => ["symbol","name"]
  | .priority => ["morePrecision","lessPrecision"]
  | .style => ["percent","currency"]

def Site.values (k : Site) := k.first :: k.other
def Site.choices : Site → List String
  | .style => Field.style.choices
  | .currencyDisplay _ => Field.currency.choices
  | .locale _ => ["lookup","best fit"]
  | .usage => ["sort","search"]
  | .sensitivity => ["base","accent","case","variant"]
  | .formatMatcher => ["basic","best fit"]
  | .priority => ["auto","morePrecision","lessPrecision"]

def Site.fallback : Site → String
  | .locale _ | .formatMatcher => "best fit"
  | .usage => "sort"
  | .sensitivity => "variant"
  | .currencyDisplay _ => "symbol"
  | .priority => "auto"
  | .style => "decimal"

def Site.position : Site → Nat
  | .locale .collator => 1
  | .locale _ | .usage => 0
  | .sensitivity => 5
  | .formatMatcher => 17
  | .currencyDisplay _ => 4
  | .priority => 16
  | .style => 2

def Site.through (k : Site) := (Options.names k.owner).take k.position ++ [k.key]
def Site.later (k : Site) := (Options.names k.owner).drop (k.position + 1)

theorem partition (k : Site) : k.through ++ k.later = Options.names k.owner := by
  cases k with
  | locale s => cases s <;> rfl
  | _ => rfl

inductive Input where
  | missing | text (s : Text) | method (s : Text) | minusOne | null
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Value
  | .missing => .undef
  | .text s => textValue s
  | .method _ => .object 1
  | .minusOne => .primitive (.number (.ofInt (-1)))
  | .null => .primitive .null

def Input.spelling : Input → Option Text
  | .missing => none
  | .text s | .method s => some s
  | .minusOne => some (ascii "-1")
  | .null => some (ascii "null")

def usable (x : Input) := (x.spelling.map Strings.allowed).getD true

/-- The extra dictionary is either absent, keyed by any, or keyed by
currency. The non-string key is converted with hint string before this
lookup, and before constructing the Intl instance. -/
def extras (k : Site) (v : Input) : Digits.Access.Entries :=
  match k with
  | .style => if v.spelling = some (ascii "currency") then [("currency",textValue (ascii "CNY"))] else []
  | .currencyDisplay true => [("style",textValue (ascii "currency")),("currency",textValue (ascii "XDR"))]
  | _ => []

def entries (k : Site) (x : Input) :=
  match x with
  | .missing => extras k x
  | _ => (k.key,x.value) :: extras k x

def bag (k x) := Digits.Access.literal (entries k x)
def realm (k : Site) (x : Input) : Heap Unit := ⟨[{},Options.Choice.object,{},bag k x],()⟩

theorem lookup (k x) : Digits.Access.peek (bag k x) k.key = x.value := by
  cases k with
  | style =>
    cases x with
    | text u | method u =>
      simp only [bag,entries,extras]
      split <;> rfl
    | _ => rfl
  | currencyDisplay visible => cases visible <;> cases x <;> rfl
  | _ => cases x <;> rfl

def specific (k : Site) (x : Input) (t : Text) : Bool :=
  match k with
  | .style => if t = ascii "currency" then
      decide (Digits.Access.peek (bag k x) "currency" = textValue (ascii "CNY"))
    else decide (t ≠ ascii "unit")
  | .currencyDisplay true => decide (Digits.Access.peek (bag k x) "style" = textValue (ascii "currency") ∧
      Digits.Access.peek (bag k x) "currency" = textValue (ascii "XDR"))
  | .currencyDisplay false => decide (Digits.Access.peek (bag k x) "style" = .undef)
  | .sensitivity => decide (Digits.Access.peek (bag k x) "usage" = .undef)
  | _ => true

end JsProof.Objects.Intl.TestString
