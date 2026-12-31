import ObjectIntlPlainNumberLayout
import ObjectIntlNumberUnitSyntax
import ObjectIntlArrayJoin

/-!
Canonicalize the four explicit locale arguments and an omitted
argument. Keep both outcomes for useGrouping and all explicitly
supplied widths. The EUR minor unit count remains a parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberRebuild
open Values (Text)
open Options (ascii)
open Digits.Access (literal peek Entries)
set_option exponentiation.threshold 4096

inductive Locale where
  | missing | polish | singleton | empty | german
  deriving Repr, Lean.ToExpr, DecidableEq

def Locale.order : Locale → List Text
  | .polish | .singleton => [ascii "pl"]
  | .german => [ascii "de"]
  | _ => []

def Locale.array (l : Locale) := decide (l = .singleton ∨ l = .empty ∨ l = .german)

structure Listed (l : Locale) : Prop where
  codes : ∀ x ∈ l.order, Language.Necessary x ∧ Canonical.normalized x = x
  message : l.array = true → ∀ h, Options.Vector.Layout l.order h →
    ArrayJoin.Executes Options.Vector.joinOps h (.object 4) .undef
      (.normal (Options.Vector.joined l.order),h) l.order.length

theorem listed (l : Locale) : Listed l := by
  refine ⟨?_,?_⟩
  · intro x mem
    cases l <;> cases mem <;> first | exact ⟨Canonical.envelope rfl,rfl⟩ | contradiction
  · intro _ h layout
    exact Options.Vector.joined_correct layout (by cases l <;> rfl)

inductive Config where
  | omitted | percent | money | code | grouped | bare | wide | minimum | maximum | three | five
  deriving Repr, Lean.ToExpr, DecidableEq

def money : Entries := [("style",Format.primitive "currency"),("currency",Format.primitive "EUR")]
def Config.fields : Config → Entries
  | .omitted => []
  | .percent => [("style",Format.primitive "percent")]
  | .money => NumberRebuild.money
  | .code => NumberRebuild.money ++ [("currencyDisplay",Format.primitive "code")]
  | .grouped => [("useGrouping",.primitive (.flag true))]
  | .bare => [("useGrouping",.primitive (.flag false))]
  | .wide => [("minimumIntegerDigits",Format.natural 2)]
  | .minimum => [("minimumFractionDigits",Format.natural 6)]
  | .maximum => [("maximumFractionDigits",Format.natural 1)]
  | .three => [("maximumSignificantDigits",Format.natural 3)]
  | .five => [("maximumSignificantDigits",Format.natural 5)]

def Config.bag (p : Config) := if p = .omitted then ({} : Object) else literal p.fields

def Config.input : Config → Digits.Input
  | .minimum => {low:=some (.ofNat 6)}
  | .maximum => {high:=some (.ofNat 1)}
  | .three => {last:=some (.ofNat 3)}
  | .five => {last:=some (.ofNat 5)}
  | _ => {}

def Config.base (eur : Nat) : Config → Digits.Limits
  | .percent => ⟨0,0⟩
  | .money | .code => .currency eur
  | _ => .decimal

def Config.slots (p : Config) (eur : Nat) := p.input.parts (Config.base eur p)

def Config.group : Config → Value
  | .grouped => .primitive (.flag true)
  | .bare => .primitive (.flag false)
  | _ => .undef

structure Initialized (p : Config) (eur : Nat) : Prop where
  options : Digits.Access.Read p.bag p.input
  widths : Digits.Evaluated p.input (Config.base eur p) (.ok (p.slots eur))
  integer : Round.width (peek p.bag "minimumIntegerDigits") = some (if p = .wide then 2 else 1)
  group : peek p.bag "useGrouping" = p.group
  currency : p = .money ∨ p = .code →
    peek p.bag "style" = Format.primitive "currency" ∧
    peek p.bag "currency" = Format.primitive "EUR" ∧ NumberUnit.Currency (ascii "EUR")
  code : p = .code → peek p.bag "currencyDisplay" = Format.primitive "code"
  percent : p = .percent → peek p.bag "style" = Format.primitive "percent"

theorem initialized (p : Config) (eur : Nat) : Initialized p eur := by
  refine ⟨Digits.Access.interpreted ?_,Digits.evaluated ?_,?_,?_,?_,?_,?_⟩
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · rintro (rfl|rfl) <;> exact ⟨rfl,rfl,NumberUnit.currency_iff.mp rfl⟩
  · rintro rfl;rfl
  · rintro rfl;rfl

end JsProof.Objects.Intl.NumberRebuild
