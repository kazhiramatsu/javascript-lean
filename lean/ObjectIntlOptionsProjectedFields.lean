import ObjectIntlChoiceValue
import ObjectIntlDigitsAccess
import ObjectIntlResultField

/-!
ECMA-402 2026 §§16.1.1–3 and 16.3.2. Construct the literal option bag
in source order. Each context fixes the independent options needed before
the selected field is read and determines whether it appears in the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionsProjected
open Values (Text)
open Options (ascii validate Decision)
open Options.Choice (Input textValue)
open Digits.Access (Entries literal peek)

inductive Field where
  | style | currency | unit | notation | rounding | compact | sign
  deriving Repr, Lean.ToExpr, DecidableEq

def Field.key : Field → String
  | .style => "style"
  | .currency => "currencyDisplay"
  | .unit => "unitDisplay"
  | .notation => "notation"
  | .rounding => "roundingMode"
  | .compact => "compactDisplay"
  | .sign => "signDisplay"

def Field.choices : Field → List String
  | .style => ["decimal","percent","currency","unit"]
  | .currency => ["code","symbol","narrowSymbol","name"]
  | .unit => ["short","narrow","long"]
  | .notation => ["standard","scientific","engineering","compact"]
  | .rounding => ["ceil","floor","expand","trunc","halfCeil","halfFloor","halfExpand","halfTrunc","halfEven"]
  | .compact => ["short","long"]
  | .sign => ["auto","never","always","exceptZero","negative"]

def Field.fallback : Field → Text
  | .style => ascii "decimal"
  | .currency => ascii "symbol"
  | .unit | .compact => ascii "short"
  | .notation => ascii "standard"
  | .rounding => ascii "halfExpand"
  | .sign => ascii "auto"

theorem default_legal (k : Field) : validate k.choices k.fallback = .accepted k.fallback := by
  cases k <;> rfl

inductive Form where
  | undef | standard | scientific | engineering | compact
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.tag : Form → String
  | .undef | .standard => "standard"
  | .scientific => "scientific"
  | .engineering => "engineering"
  | .compact => "compact"

def string (s : String) := textValue (ascii s)
def Form.value (f : Form) := if f = .undef then Value.undef else string f.tag

inductive Measure where
  | hour | percentUnit | percentStyle | decimal
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Site where
  | notation
  | compact (mode : Form)
  | sign
  | unit (kind : Measure)
  | rounding (empty : Bool)
  | style
  | currency (style : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.field : Site → Field
  | .notation => .notation
  | .compact _ => .compact
  | .sign => .sign
  | .unit _ => .unit
  | .rounding _ => .rounding
  | .style => .style
  | .currency _ => .currency

def entries (c : Site) (x : Input) : Entries :=
  let pair := (c.field.key,x.value)
  match c with
  | .compact mode => [("notation",mode.value),pair]
  | .unit .hour => [("style",string "unit"),pair,("unit",string "hour")]
  | .unit .percentUnit => [("style",string "unit"),pair,("unit",string "percent")]
  | .unit .percentStyle | .currency false => [("style",string "percent"),pair]
  | .currency true => [("style",string "currency"),("currency",string "EUR"),pair]
  | .style => [pair,("unit",string "gigabit")]
  | .rounding true => []
  | _ => [pair]

def bag (c x) := literal (entries c x)

def enabled : Site → Bool
  | .compact .compact => true
  | .compact _ => false
  | .unit .hour | .unit .percentUnit => true
  | .unit _ => false
  | .currency active => active
  | _ => true

/-- Omitted roundingMode is the sole case with no own property. The
style variation supplies a valid unit but no currency code. -/
def closed (s : Site) (x : Input) : Bool :=
  match s with
  | .rounding true => decide (x = .missing)
  | .style => decide (x.text ≠ some (ascii "currency"))
  | _ => true

theorem lookup {s x} (ok : closed s x = true) : peek (bag s x) s.field.key = x.value := by
  cases s with
  | rounding b =>
    cases b
    · rfl
    · rw [closed,decide_eq_true_eq] at ok
      rw [ok];rfl
  | unit name => cases name <;> rfl
  | currency style => cases style <;> rfl
  | _ => rfl

def exposed (s : Site) (x : Input) :=
  let get := peek (bag s x)
  match s.field with
  | .currency => decide (get "style" = string "currency")
  | .unit => decide (get "style" = string "unit")
  | .compact => decide (get "notation" = string "compact")
  | _ => true

theorem exposure (s x) : exposed s x = enabled s := by
  cases s with
  | compact f => cases f <;> rfl
  | unit name => cases name <;> rfl
  | currency style => cases style <;> rfl
  | _ => rfl

theorem omission (x : Input) :
    (bag (.rounding true) x).own (Options.field "roundingMode") = none ∧
    (bag (.rounding false) .missing).own (Options.field "roundingMode") = some (.fresh .undef) :=
  ⟨rfl,rfl⟩

end JsProof.Objects.Intl.OptionsProjected
