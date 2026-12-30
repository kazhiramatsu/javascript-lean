import ObjectIntlExponentInput
import ObjectIntlSignPartsBound

/-!
PartitionNotationSubPattern on a positive mantissa, or on a non-finite
Number. Standard defaults fix the fractional grid. Scientific and
engineering notation use the same rounding settings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Exponent
open Values (Text)
open Sign (Site Data Parts part profile)
open Digits.Access (literal Walk peek plain walk)

inductive Scale where
  | triple | single
  deriving Repr, Lean.ToExpr, DecidableEq

def Scale.name : Scale → String
  | .triple => "engineering"
  | .single => "scientific"

def Scale.power : Scale → Int → Int
  | .triple => engineering
  | .single => scientific

def options (s : Scale) := [("notation",Sign.string s.name)]
def bag (s : Scale) := literal (options s)

def slots : Digits.Parts := Sign.Style.plain.slots

structure Initialized (s : Scale) : Prop where
  reads : ∀ c : Calls Unit, Walk c ⟨[{},bag s],()⟩ 1 (bag s) (Options.names .number)
  observed : peek (bag s) "notation" = Sign.string s.name
  sign : peek (bag s) "signDisplay" = .undef
  defaults : Digits.Evaluated {} .decimal (.ok slots)
  grid : ∀ m, s = .triple → s.power m ≤ m ∧ m < (m/3 + 1)*3

theorem initialized (s : Scale) : Initialized s := by
  refine ⟨fun c => walk c rfl rfl (plain _) _,rfl,rfl,(Sign.initialized .plain .auto).digits,?_⟩
  intro m h; cases h; exact floorMultiple m

def digits (e : Int) : Parts :=
  let power := part "exponentInteger" (Round.decimal e.natAbs)
  part "exponentSeparator" [69] ::
    if e < 0 then [part "exponentMinusSign" [45],power] else [power]

def mantissa (r : Result) := r.raw.layout 1 false

def notationParts (d : Data) (r : Result) :=
  Sign.numeral d (mantissa r) ++ digits r.power

def safe (r : Result) :=
  (mantissa r).wellFormed && decide ((mantissa r).whole.length ≤ 3)

def number (s : Scale) (n : Sample) : Option Result :=
  calculate s.power slots n.decimal

def checked (s : Scale) (n : Sample) :=
  match number s n with
  | none => false
  | some r => safe r

theorem coverage (s n) : checked s n = true := by
  cases s <;> cases n <;> rfl

def finish (d : Data) (s : Scale) : Input → Parts
  | .nan => Sign.partition d .plain .auto .nan
  | .infinity b => Sign.partition d .plain .auto (.infinity b)
  | .finite n => match number s n with
    | some r => notationParts d r
    | none => []

theorem formatted (d : Data) (s : Scale) (n : Sample) :
    ∃ r, Scaled s.power slots n.decimal r ∧ (mantissa r).WellFormed ∧
      (mantissa r).whole.length ≤ 3 ∧ finish d s (.finite n) = notationParts d r := by
  have ok := coverage s n
  rw [checked] at ok
  cases h : number s n with
  | none => rw [h] at ok; cases ok
  | some r =>
    rw [h] at ok
    change safe r = true at ok
    rw [safe,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨r,calculated h,Round.Body.sound ok.1,ok.2,by rw [finish,h]⟩

end JsProof.Objects.Intl.Exponent
