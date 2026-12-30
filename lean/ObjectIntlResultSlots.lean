import ObjectIntlResultTable
import ObjectIntlRecordRead

/-!
ECMA-402 2026, Tables 3, 15, 25, 28 and 32–34. Input option
schedules differ from the output tables. Handle fixed primitive options,
including significant-digit rounding with auto priority. Locale-specific
field values are never selected to satisfy a source assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text)
open Options (ascii)
open Options.Record (Bag read)

inductive Form where
  | list | relative | word | currency | significant
  | collate | dayPeriod | digits | calendar
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Profile where
  | direct | notation | extensions | matched
  deriving DecidableEq, Repr, Lean.ToExpr

def Form.profile : Form → Profile
  | .list | .relative | .word | .currency => .direct
  | .significant => .notation
  | .collate => .extensions
  | .dayPeriod | .digits | .calendar => .matched

def Form.service : Form → Service
  | .list => .list
  | .relative => .relative
  | .word => .segmenter
  | .currency => .number
  | .significant => .plural
  | .collate => .collator
  | .dayPeriod | .digits | .calendar => .dateTime

def text (s : String) := Value.primitive (.text (ascii s))
def num (n : Nat) := Value.primitive (.number (.ofNat n))

inductive Literal where
  | str (v : String)
  | number (n : Nat)
  | flag (b : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

def Literal.denote : Literal → Value
  | .str v => text v
  | .number n => num n
  | .flag b => .primitive (.flag b)

abbrev Fields := List (String × Literal)

def limits : Fields := [("minimumSignificantDigits",.number 1),("maximumSignificantDigits",.number 2)]
def Form.fields : Form → Fields
  | .list | .relative => []
  | .word => [("granularity",.str "word")]
  | .currency => ("style",.str "currency") :: ("currency",.str "EUR") ::
      ("currencyDisplay",.str "symbol") :: limits
  | .significant => limits
  | .collate => [("numeric",.flag true),("caseFirst",.str "upper")]
  | .dayPeriod => [("dayPeriod",.str "short"),("hour",.str "numeric"),("minute",.str "numeric")]
  | .digits => [("fractionalSecondDigits",.number 3),("minute",.str "numeric"),("second",.str "numeric")]
  | .calendar => [("hourCycle",.str "h24"),("weekday",.str "short"),("era",.str "short"),
      ("year",.str "numeric"),("month",.str "numeric"),("day",.str "numeric"),("hour",.str "numeric"),
      ("minute",.str "numeric"),("second",.str "numeric"),("timeZoneName",.str "short")]

def Form.options (f : Form) : Bag := f.fields.reverse.map fun (k,v) => (k,v.denote)

def rounding := ["roundingIncrement","roundingMode","roundingPriority","trailingZeroDisplay"]
def magnitude := ["minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
  "minimumSignificantDigits","maximumSignificantDigits"]

/-- Order before dropping absent slots. No client-supplied expected names
    are an input to this function. -/
def Form.layout (f : Form) : Names :=
  let rows := match f with
    | .list => ["locale","type","style"]
    | .relative => ["locale","style","numeric","numberingSystem"]
    | .word => ["locale","granularity"]
    | .currency => ["locale","numberingSystem","style","currency","currencyDisplay","currencySign",
        "unit","unitDisplay"] ++ magnitude ++
        ["useGrouping","notation","compactDisplay","signDisplay"] ++ rounding
    | .significant => ["locale","type","notation","compactDisplay"] ++ magnitude ++
        ["pluralCategories"] ++ rounding
    | .collate => ["locale","usage","sensitivity","ignorePunctuation","collation","numeric","caseFirst"]
    | .dayPeriod | .digits | .calendar =>
      ["locale","calendar","numberingSystem","timeZone","hourCycle","hour12"] ++
        Options.components ++ ["dateStyle","timeStyle"]
  rows.map ascii

/-- The source supplies at least one significant-digit bound and auto
    rounding priority. SetNumberFormatDigitOptions therefore chooses
    significant digits alone. The restricted forms also use standard
    notation, and NumberFormat uses the currency style. -/
def significant (b : Bag) : Bool :=
  decide (read b "roundingPriority" = .undef) &&
  (decide (read b "minimumSignificantDigits" ≠ .undef) ||
   decide (read b "maximumSignificantDigits" ≠ .undef))

def digitsPresent (b : Bag) (k : Text) : Bool :=
  if k = ascii "minimumFractionDigits" ∨ k = ascii "maximumFractionDigits" then !significant b
  else if k = ascii "minimumSignificantDigits" ∨ k = ascii "maximumSignificantDigits" then significant b
  else if k = ascii "compactDisplay" then decide (read b "notation" = text "compact")
  else true

def Form.assigned (f : Form) (k : Text) : Bool :=
  match f with
  | .currency =>
    if k = ascii "unit" ∨ k = ascii "unitDisplay" then decide (read f.options "style" = text "unit")
    else if k = ascii "currency" ∨ k = ascii "currencyDisplay" ∨ k = ascii "currencySign" then
      decide (read f.options "style" = text "currency")
    else digitsPresent f.options k
  | .significant => digitsPresent f.options k
  | .dayPeriod | .digits | .calendar =>
    if k = ascii "dateStyle" then decide (read f.options "dateStyle" ≠ .undef)
    else if k = ascii "timeStyle" then decide (read f.options "timeStyle" ≠ .undef)
    else true
  | _ => true

/-- Extension support may vary with the implementation. A best-fit date
    pattern may omit requested components or add unrequested ones.
    HourCycle and hour12 are both determined by presence of hour. -/
structure Host where
  extension : String → Bool
  component : Text → Bool

def Form.provided (f : Form) (host : Host) (k : Text) : Bool :=
  match f.profile with
  | .extensions =>
    if k = ascii "numeric" then host.extension "kn"
    else if k = ascii "caseFirst" then host.extension "kf"
    else true
  | .matched =>
    if k = ascii "hourCycle" ∨ k = ascii "hour12" then host.component (ascii "hour")
    else if Options.components.any (fun name => decide (k = ascii name)) then host.component k
    else true
  | _ => true

def Form.present (f : Form) (host : Host) (k : Text) :=
  f.assigned k && f.provided host k

def Form.keys (f : Form) (host : Host) := f.layout.filter (f.present host)

def Compatible (f : Form) (host : Host) (ws : Names) :=
  ∀ k ∈ ws, f.provided host k = true

theorem automatic {f : Form} (simple : f.profile = .direct ∨ f.profile = .notation)
    (host : Host) (ws : Names) : Compatible f host ws := by
  intro k _
  rw [Form.provided]
  rcases simple with h | h <;> rw [h] <;> rfl

theorem relevant (host : Host) :
    Compatible .collate host [ascii "numeric",ascii "caseFirst"] ↔
      host.extension "kn" = true ∧ host.extension "kf" = true := by
  constructor
  · intro compat
    exact ⟨compat _ (.head _),compat _ (.tail _ (.head _))⟩
  · rintro ⟨kn,kf⟩ k mem
    cases mem with
    | head => exact kn
    | tail _ tail =>
      cases tail with
      | head => exact kf
      | tail _ no => cases no

theorem clock (host : Host) :
    Form.provided .calendar host (ascii "hour12") = host.component (ascii "hour") ∧
    Form.provided .calendar host (ascii "hourCycle") = host.component (ascii "hour") := ⟨rfl,rfl⟩

end JsProof.Objects.Intl.ResultTable
