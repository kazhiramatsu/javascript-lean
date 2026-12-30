import ObjectIntlRoundSetup
import ObjectIntlPluralExact

/-!
ECMA-402 17.5.2 dispatches a finite scalar to FormatNumericToString, then PluralRuleSelect. Keep the formatted string as an explicit input to an arbitrary classifier. Limit the old ToNumber route to small, exact, non-negative machine integers. The new route consumes decimal strings without intermediate binary rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralDecimal
open Values (Text Number)
open MathRange (Category)
open Digits.Access (Walk walk plain literal)
open Options (ascii)

inductive Direction where
  | ceil | floor
  deriving Repr, DecidableEq, Lean.ToExpr

def Direction.name : Direction → String
  | .ceil => "ceil"
  | .floor => "floor"

def Direction.mode : Direction → Round.Mode
  | .ceil => .ceil
  | .floor => .floor

def settings (d : Direction) : Round.Settings :=
  ⟨⟨some ⟨0,0⟩,none,1,.auto⟩,d.mode,1,false,false⟩

def entries (d : Direction) : Digits.Access.Entries :=
  [("roundingMode",.primitive (.text (ascii d.name))),
   ("maximumFractionDigits",.primitive (.number .posZero))]

def previous := Options.resolve .plural ++ ["type"] ++ Options.digits

def Reads (d : Direction) (order : List String) :=
  ∀ call, Walk call (Round.scene (entries d)) 1 (literal (entries d)) order

structure Configured (d : Direction) : Prop where
  prior : Reads d previous
  current : Reads d (Options.names .plural)
  digits : Round.SettingsOf (literal (entries d)) (settings d)

theorem configured {d : Direction}
    (ok : Round.resolve (literal (entries d)) = some (settings d)) : Configured d :=
  have reads (order : List String) : Reads d order :=
    fun call => walk call rfl rfl (plain (entries d)) order
  ⟨reads _,reads _,Round.configured ok⟩

/-- The 2025 route takes a Number first. After the exact integer check,
    reparsing the decimal rendering does not change its mathematical value. -/
def viaNumber (codec : Strings.Codec) (v : Value) : Option Text := do
  let .normal n ← codec.asNumber v | none
  guard (n ≠ .negZero)
  let some (.integer z) := MathRange.number codec n | none
  guard (0 ≤ z)
  codec.number n

def read (current : Bool) (codec : Strings.Codec) (v : Value) :=
  match v with
  | .primitive (.text s) => if current then some s else viaNumber codec v
  | .primitive (.number _) => viaNumber codec v
  | _ => none

def finish (settings : Round.Settings) (label : Text → Category)
    (t : Heap S) (u : Text) : Option (Outcome S Category) := do
  let result ← Round.format settings u
  return (.normal (label result.code),t)

def select (d : Direction) (current : Bool) (codec : Strings.Codec)
    (slots : Slots) (i : ObjectId) (v : Value) (label : Text → Category) (h : Heap S) :=
  enter slots Service.plural.name (.object i) [v] h fun _ vs t =>
    (read current codec (vs.headD .undef)).bind (finish (settings d) label t)

def Produces (d : Direction) (current : Bool) (codec : Strings.Codec) (v : Value) (code : Text) :=
  (∃ ts result, read current codec v = some ts ∧
    Round.Formatted (settings d) ts result ∧ result.code = code) ∧
  ∀ slots i, slots i Service.plural.name = true →
    ∀ label (h : Heap Unit), select d current codec slots i v label h = some (.normal (label code),h)

theorem produced {d current codec v ts out}
    (input : read current codec v = some ts)
    (printed : Round.format (settings d) ts = some out) : Produces d current codec v out.code := by
  refine ⟨⟨ts,out,input,Round.formatted printed,rfl⟩,?_⟩
  intro slots i ready label h
  rw [select,accepts ready]
  change (read current codec v).bind _ = _
  rw [input]
  change finish (settings d) label h ts = _
  rw [finish,printed];rfl

end JsProof.Objects.Intl.PluralDecimal
