import ObjectIntlPluralData
import ObjectIntlPluralNotation
import ObjectIntlPluralOrderInput
import ObjectIntlRoundSetup

/-!
ECMA-402 (2026) §§17.1.1, 17.5.1-2 on French cardinal rules. PluralRuleSelect is implementation-defined. The ICUs to which this applies must use the French CLDR 48 cardinal rule and the stated compact exponent for the requested quantities. The premise is explicit. No compact exponent is applied before FormatNumericToString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralFrench
open Values (Text)
open Options (ascii)
open MathRange (Category)
open Digits.Access (literal)
open PluralData (Operand cardinal)

inductive Term where
  | million | mixed | micro
  deriving DecidableEq, Repr, Lean.ToExpr

def Term.source : Term → String
  | .million => "1e6"
  | .mixed => "1.5e6"
  | .micro => "1e-6"

def Term.code : Term → Text
  | .million => ascii "1000000"
  | .mixed => ascii "1500000"
  | .micro => ascii "0.000001"

def form (compact : Bool) := if compact then "compact" else "standard"
def bag (compact : Bool) := [("notation",Options.Record.string (ascii (form compact)))]
def slots (compact : Bool) :=
  if compact then PluralOrder.fallback else Digits.Input.parts {} .decimal

def settings (compact : Bool) : Round.Settings :=
  ⟨slots compact,.halfExpand,1,false,true⟩

inductive Selected : Bool → Digits.Parts → Prop where
  | standard {p} : Digits.Evaluated {} .decimal (.ok p) → Selected false p
  | fallback : Selected true PluralOrder.fallback

structure Configured (compact : Bool) : Prop where
  readNotation : PluralNotation.Correct (bag compact) (ascii (form compact)) (ascii "short")
    (if compact then some (Options.Record.string (ascii "short")) else none)
  digits : Digits.Access.Read (literal (bag compact)) {}
  options : ∀ call, Digits.Access.Walk call (Round.scene (bag compact)) 1
    (literal (bag compact)) (Options.names .plural)
  chosen : Selected compact (slots compact)

theorem configured (compact : Bool) : Configured compact := by
  refine ⟨PluralNotation.correct ?_, Digits.Access.interpreted ?_,?_,?_⟩
  · cases compact <;> kernel_rfl
  · cases compact <;> kernel_rfl
  · exact fun call => Digits.Access.walk call rfl rfl (Digits.Access.plain _) _
  · cases compact
    · exact .standard (Digits.evaluated (by kernel_rfl))
    · exact .fallback

/-- Fixed support: a rounded unit-scale decimal or a quantity in the millions.
    Keep the fully expanded integer operand for CLDR. -/
def operand (compact : Bool) (body : Round.Body) : Operand :=
  let i := Round.fromUnits body.whole
  let e := if compact && decide (1000000 ≤ i ∧ i < 1000000000) then 6 else 0
  ⟨i,Round.fromUnits body.fraction,body.fraction.length,e⟩

def data (compact : Bool) (out : Round.Output) :=
  cardinal .fr (operand compact out.body)

def output (compact : Bool) (x : Term) : Round.Output :=
  if compact || decide (x ≠ .micro) then
    match x with
    | .micro => ⟨false,⟨ascii "0",ascii "000001"⟩⟩
    | _ => ⟨false,⟨x.code,[]⟩⟩
  else ⟨false,⟨ascii "0",[]⟩⟩

theorem format (compact : Bool) (x : Term) :
    Round.format (settings compact) x.code = some (output compact x) := by
  cases compact <;> cases x <;> kernel_rfl

def Matches (select : Bool → Text → Category) :=
  ∀ compact x, select compact (output compact x).code = data compact (output compact x)

def cldr (compact : Bool) (s : Text) :=
  data compact ⟨false,⟨Round.integral s,(Round.fractional s).drop 1⟩⟩

theorem supported : Matches cldr := by
  intro compact x
  cases compact <;> cases x <;> kernel_rfl

def Computes (compact : Bool) (x : Term) (result : Text) :=
  Configured compact ∧ Round.Formatted (settings compact) x.code (output compact x) ∧
  ∀ select, Matches select → ascii (select compact (output compact x).code).name = result

def label (compact : Bool) (x : Term) := ascii (data compact (output compact x)).name

theorem computes (compact : Bool) (x : Term) : Computes compact x (label compact x) := by
  refine ⟨configured _,Round.formatted (format ..),?_⟩
  intro select matchData
  rw [matchData]
  rfl

end JsProof.Objects.Intl.PluralFrench
