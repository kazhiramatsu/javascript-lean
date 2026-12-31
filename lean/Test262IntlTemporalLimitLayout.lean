import Test262IntlTemporalLimitNumeric
import ObjectIntlTemporalLimitProjection

/-!
Specify the calendar data as a projection of an otherwise arbitrary
locale pattern. Each ISO date uses zero-padded month. The Gregorian
profile has unpadded month. Neither source nor punctuation is inferred
from a successful Test262 assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Intl.NumberSpan (Item)

def fill (calendar : Calendar) (f : Column) : Text :=
  match calendar,f with
  | .iso,.month => [48]
  | _,_ => []

def displayed (c : Calendar) (k : Step) : Text := fill c k.column ++ numeral k

def cell (c : Calendar) (pair : Bool) (s : Shape) (h : Bool) (f : Column) : Item :=
  ⟨ascii f.id,displayed c ⟨s,h,f⟩,endpoint pair h⟩

def block (c : Calendar) (pair s high) :=
  let one := cell c pair s high
  match c,s with
  | .iso,.yearMonth => [one .year,one .month]
  | .iso,_ => [one .year,one .month,one .day]
  | .gregorian,.yearMonth => [one .month,one .year]
  | .gregorian,_ => [one .month,one .day,one .year]

def layout (c : Calendar) (pair : Bool) (s : Shape) (high : Bool) :=
  if pair then block c true s false ++ block c true s true else block c false s high

def selector (pair : Bool) (k : Step) := request pair k.high (ascii k.column.id)

def Requested (k : Step) := k.kind ≠ .yearMonth ∨ k.column ≠ .day

theorem requested {k m} (present : k ∈ wanted m) : Requested k := by
  rcases k with ⟨s,h,f⟩
  cases s with
  | date => exact .inl nofun
  | dateTime => exact .inl nofun
  | yearMonth =>
    right
    cases f with
    | year | month => exact nofun
    | day =>
      rcases m with ⟨r,p⟩
      have absent : (Step.mk .yearMonth h .day) ∉ wanted ⟨r,p⟩ := by
        cases h <;> cases r <;> cases p <;> decide +kernel
      contradiction

theorem marked (pair) (k : Step) : relevant (selector pair k).kind = true := by
  rcases k with ⟨s,h,f⟩
  cases f <;> rfl

theorem select (c pair) (k : Step) (legal : Requested k) :
    find (selector pair k) (layout c pair k.kind k.high) = some (displayed c k) := by
  rcases k with ⟨s,h,f⟩
  cases s with
  | date | dateTime => cases c <;> cases pair <;> cases h <;> cases f <;> kernel_rfl
  | yearMonth =>
    cases f with
    | year | month => cases c <;> cases pair <;> cases h <;> kernel_rfl
    | day => cases legal with
      | inl no | inr no => exact False.elim (no rfl)

theorem converts (c k) : NumericText.toNumber (displayed c k) = some (numeric k) := by
  rcases k with ⟨s,h,f⟩
  cases c with
  | gregorian => exact parsed _
  | iso =>
    cases f with
    | year | day => exact parsed _
    | month => cases s <;> cases h <;> kernel_rfl

end JsProof.Test262.IntlTemporalLimit
