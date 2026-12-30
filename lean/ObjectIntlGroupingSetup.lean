import ObjectIntlGroupingOption
import ObjectIntlCompactProfile

/-!
Fresh NumberFormat option literals. Resolve useGrouping from the value
actually read. Compact uses the same no-digits branch as IntlCompact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Grouping
open Values (Text)
open Digits.Access (Entries literal peek Walk)
open ArrayCallback (boolean)
open GroupDigits (Mode)
open Options (ascii)

inductive Place where
  | german | american | indian
  deriving Repr, Lean.ToExpr, DecidableEq

def Place.code : Place → String
  | .german => "de-DE"
  | .american => "en-US"
  | .indian => "en-IN"

def site (s : Text) := [Place.german,.american,.indian].find? fun x => decide (s = ascii x.code)

inductive Setting where
  | omitted | enabled | disabled | always | min2 | compact
  deriving Repr, Lean.ToExpr, DecidableEq

def Setting.compactMode (x : Setting) := decide (x = .compact)

def Setting.options : Setting → Entries
  | .omitted => []
  | .enabled => [("useGrouping",boolean true)]
  | .disabled => [("useGrouping",boolean false)]
  | .always => [("useGrouping",Sign.string "always")]
  | .min2 => [("useGrouping",Sign.string "min2")]
  | .compact => [("notation",Sign.string "compact")]

def Setting.bag (x : Setting) := literal x.options
def Setting.value (x : Setting) := peek x.bag "useGrouping"

def spelling : Setting → Text
  | .always => ascii "always"
  | .min2 => ascii "min2"
  | _ => []

def Setting.mode : Setting → Mode
  | .omitted => .auto
  | .enabled | .always => .always
  | .disabled => .never
  | .min2 | .compact => .min2

def Setting.slots (x : Setting) :=
  if x.compactMode then Compact.slots else Sign.Style.plain.slots

structure Setup (x : Setting) : Prop where
  read : ∀ c : Calls Unit, Walk c ⟨[{},x.bag],()⟩ 1 x.bag (Options.names .number)
  notationValue : peek x.bag "notation" = if x.compactMode then Sign.string "compact" else .undef
  converted : x.value ≠ .undef → x.value ≠ boolean true → ArrayCallback.truth x.value = true →
    x.value = .primitive (.text (spelling x))
  option : Selected x.compactMode x.value (spelling x) (some x.mode)
  compact : x.compactMode = true → Compact.choose false false = some x.slots
  standard : x.compactMode = false → Digits.Evaluated {} .decimal (.ok x.slots)

theorem setup (x : Setting) : Setup x := by
  refine ⟨fun c => Digits.Access.walk c rfl rfl (Digits.Access.plain _) _,?_,?_,?_,?_,?_⟩
  · cases x <;> rfl
  · cases x <;> decide
  · have exactMode : get x.compactMode x.value (spelling x) = some x.mode := by cases x <;> rfl
    rw [← exactMode]
    exact selected ..
  · intro compact; rw [Setting.slots,compact];rfl
  · intro plain; rw [Setting.slots,plain]
    exact (Sign.initialized .plain .auto).digits

inductive Amount where
  | hundred | thousand | myriad | lakh
  deriving Repr, Lean.ToExpr, DecidableEq

def Amount.units : Amount → Nat
  | .hundred => 100
  | .thousand => 1000
  | .myriad => 10000
  | .lakh => 100000

def Amount.decimal (a : Amount) : Round.Decimal := ⟨false,a.units,0⟩
def Amount.text (a : Amount) := Round.decimal a.units

theorem exactInput (a : Amount) : Round.Exact a.text a.decimal := by
  apply Round.parsed
  cases a <;> rfl

end JsProof.Objects.Intl.Grouping
