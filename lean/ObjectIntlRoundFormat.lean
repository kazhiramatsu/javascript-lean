import ObjectIntlRoundCompose
import ObjectIntlRoundExpected

/-!
The supported decimal formatter uses the standard notation and reflects
the sign on zero. Default grouping is admitted for one integer digit.
A decoded input and a rounding derivation are mandatory for every row,
independently of any locale's available set of numbering systems.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)

structure Settings where
  slots : Digits.Parts
  direction : Mode
  width : Nat
  strip : Bool
  ungrouped : Bool
  deriving Repr, Lean.ToExpr

structure Output where
  negative : Bool
  body : Body
  deriving Repr, Lean.ToExpr

def Output.code (out : Output) := signed out.negative out.body.code

def render (o : Settings) (x : Decimal) : Option Output :=
  match run o.direction x o.slots with
  | none => none
  | some raw =>
    let b := raw.layout o.width o.strip
    if b.wellFormed && (o.ungrouped || decide (b.whole.length = 1))
    then some ⟨x.negative,b⟩ else none

def format (o : Settings) (s : Text) := (parse s).bind (render o)

structure Formatted (o : Settings) (s : Text) (out : Output) : Prop where
  derived : ∃ x raw, Exact s x ∧ Rounded o.direction x o.slots raw ∧
    out = ⟨x.negative,raw.layout o.width o.strip⟩
  decimal : out.body.WellFormed
  grouping : o.ungrouped = true ∨ out.body.whole.length = 1

theorem formatted {o s out} (ok : format o s = some out) :
    Formatted o s out := by
  cases input : parse s with
  | none => rw [format,input] at ok; contradiction
  | some x =>
    rw [format,input] at ok
    change render o x = some out at ok
    unfold render at ok
    split at ok
    next => contradiction
    next raw hit =>
      dsimp only at ok
      split at ok
      next h =>
        cases ok
        rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
        exact ⟨⟨_,_,parsed input,rounded hit,rfl⟩,Body.sound h.1,h.2⟩
      next => contradiction

def sample (negative : Bool) := signed negative [49,46,49]

def calibration (o : Settings) (neg : Bool) :=
  match format o (sample neg) with
  | none => false
  | some out => decide (out.negative = neg ∧ out.body.fraction ≠ [])

def rendered (a : Alphabet) (f : Bool → Affix) (out : Output) :=
  localized a (f out.negative) out.body

theorem calibrates {o neg} (ok : calibration o neg = true) (a : Alphabet)
    (f : Bool → Affix) (eligible : Eligible a (f neg)) :
    ∃ out, Formatted o (sample neg) out ∧
      captures a (rendered a f out) = some (f neg) := by
  unfold calibration at ok
  split at ok
  next => contradiction
  next out found =>
    obtain ⟨sign,nonempty⟩ := of_decide_eq_true ok
    have fmt := formatted found
    refine ⟨out,fmt,?_⟩
    rw [rendered,sign]
    exact captured eligible fmt.decimal nonempty

def check (o : Settings) (src expected : Text) : Bool :=
  match format o src with
  | none => false
  | some out => decide (out.code = expected)

theorem matches_helper {o s expected} (ok : check o s expected = true) :
    ∃ out, Formatted o s out ∧ out.code = expected ∧
      ∀ (a : Alphabet) (f : Bool → Affix), rendered a f out = build a f expected := by
  unfold check at ok
  split at ok
  next => contradiction
  next out found =>
    have fmt := formatted found
    have eq := of_decide_eq_true ok
    exact ⟨out,fmt,eq,fun a f => (agreement fmt.decimal out.negative a f).symm.trans
      (congrArg (build a f) eq)⟩

end JsProof.Objects.Intl.Round
