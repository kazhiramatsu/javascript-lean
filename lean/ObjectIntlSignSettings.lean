import ObjectIntlSignInput
import ObjectIntlDigitsAccess
import ObjectIntlBound

/-!
Plain NumberFormat option literals and the two digit defaults. Currency
uses the USD minor-unit count of two. The preflight checks these settings
and matching locales in the selected runtime.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sign
open Values (Text Number)
open Digits (Limits)
open Digits.Access (Entries peek literal)
open Options (ascii)

inductive Style where
  | plain | dollars | tenths
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Display where
  | auto | always | never | exceptZero | negative
  deriving Repr, Lean.ToExpr, DecidableEq

def Display.key : Display → String
  | .auto => "auto"
  | .always => "always"
  | .never => "never"
  | .exceptZero => "exceptZero"
  | .negative => "negative"

def string (s : String) : Value := .primitive (.text (ascii s))

def options (style : Style) (mode : Display) : Entries :=
  let tail := [("signDisplay",string mode.key)]
  match style with
  | .plain => tail
  | .tenths => ("maximumFractionDigits",.primitive (.number (.ofNat 1))) :: tail
  | .dollars => [("style",string "currency"),("currency",string "USD"),
      ("currencySign",string "accounting")] ++ tail

def Style.defaults : Style → Limits
  | .dollars => .currency 2
  | _ => .decimal

def Style.limits : Style → Limits
  | .tenths => ⟨0,1⟩
  | s => s.defaults

def Style.input : Style → Digits.Input
  | .tenths => {high:=some (.ofNat 1)}
  | _ => {}

def Style.slots (s : Style) : Digits.Parts := ⟨some s.limits,none,1,.auto⟩
def bag (s m) := literal (options s m)

structure Initialized (s : Style) (m : Display) : Prop where
  reads : ∀ c : Calls Unit, Digits.Access.Walk c ⟨[{},bag s m],()⟩ 1
    (bag s m) (Options.names .number)
  sign : peek (bag s m) "signDisplay" = string m.key
  style : peek (bag s m) "style" = if s = .dollars then string "currency" else .undef
  currency : peek (bag s m) "currency" = if s = .dollars then string "USD" else .undef
  accounting : peek (bag s m) "currencySign" = if s = .dollars then string "accounting" else .undef
  maximum : peek (bag s m) "maximumFractionDigits" =
    (s.input.high.map (fun n => Value.primitive (.number n))).getD .undef
  digits : Digits.Evaluated s.input s.defaults (.ok s.slots)

set_option exponentiation.threshold 4096
theorem initialized (s m) : Initialized s m := by
  refine ⟨fun c => Digits.Access.walk c rfl rfl (Digits.Access.plain _) _,?_,?_,?_,?_,?_,?_⟩
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · apply Digits.evaluated
    cases s <;> rfl

/-- The created service owns the receiver slot. Once the format getter has
allocated a bound function, further lookups keep the same capture. -/
theorem captured (h : Bound.State) (proto fn legacy fallback) :
    let (i,start) := Bound.create .number proto h
    ∃ f t, Bound.getter .number fn legacy fallback (.object i) start =
        (.normal (.object f),t) ∧
      start.node f = none ∧ t.extra.captures f = some (.number,i) ∧
      ∀ mode other, Bound.getter .number fn mode other (.object i) t = (.normal (.object f),t) :=
  Bound.repeated (Bound.created .number proto h).2.2 _ _ _

end JsProof.Objects.Intl.Sign
