import Test262IntlPluralExactRead
import ObjectIntlPluralPrior
import Test262IntlMathRangeCheck

/-!
Positive integers include the scientific-notation literals interpreted as powers of ten. Check each exact integer only once. Its sign, finite binary64 units, and decimal conversion then apply to both endpoints of every pair, with no ordering constraint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralExact
open Values Objects


open Intl
open MathRange (Amount)
open PluralExact
open IntlMathRange (amount amount_ok)
open IntlLocaleRange (codec)
open IntlRangeErrors (Setup)

def tag : Text → Bool
  | [a,b] => Language.letter a && Language.letter b
  | _ => false

def numeralOK (n : Nat) :=
  decide (n ≤ 9007199254740991) &&
  decide (amount codec (.number (.ofNat n)) = some (.integer (.ofNat n)))

def inputs (s : Samples) :=
  !s.locales.isEmpty && !s.numbers.isEmpty && s.locales.all tag && s.numbers.all numeralOK

def exceptional : List (Number × Amount) :=
  [(.nan,.nan),(.posInfinity,.infinity false),(.negInfinity,.infinity true)]

def nonFinite (x : Number × Amount) :=
  decide (amount codec (.number x.1) = some x.2) && match x.2 with
    | .nan | .infinity _ => true
    | _ => false

def verify : Program → Bool
  | .special => exceptional.all nonFinite
  | .compare _ s => inputs s

variable {ops : Strings.Ops Unit} {s : Samples} {n : Nat} {h : Heap Unit}

theorem convert (ok : numeralOK n = true) (typed : ops.codec = codec) (h : Heap Unit) :
    Exact ops h n := by
  rw [numeralOK,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  apply number_bigint (Nat.le_trans ok.1 (by decide))
  apply amount_ok (d:=.number (.ofNat n))
  rw [typed]
  exact ok.2

structure Data (s : Samples) : Prop where
  populated : s.locales.isEmpty = false ∧ s.numbers.isEmpty = false
  tags : ∀ t ∈ s.locales, ∃ a b, t = [a,b] ∧ Language.letter a = true ∧ Language.letter b = true
  exactInputs : ∀ n ∈ s.numbers, ∀ (ops : Strings.Ops Unit), ops.codec = codec →
    ∀ h, Exact ops h n

theorem data (ok : inputs s = true) : Data s := by
  rw [inputs,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',Bool.not_eq_true',checked_all,checked_all] at ok
  refine ⟨ok.1.1,?_,fun n atN _ typed h => convert (ok.2 n atN) typed h⟩
  intro t row
  have good := ok.1.2 t row
  match t with
  | [a,b] => exact ⟨a,b,rfl,Bool.and_eq_true _ _ |>.mp good⟩
  | [] | [_] | _::_::_::_ => cases good

def initializedAt (i : ObjectId) := register (fun _ _ => false) i Service.plural

theorem ready (i : ObjectId) : initializedAt i i Service.plural.name = true :=
  initialized_here _ _ _

def Compares (range : Bool) (s : Samples) :=
  Data s ∧ ∀ t ∈ s.locales, ∀ (ops : Strings.Ops Unit), ops.codec = codec →
    ∀ h i, ∀ n ∈ s.numbers, (∀ m ∈ s.numbers, Prior (initializedAt i) i ops h n m) ∧ if range then ∀ m ∈ s.numbers,
      RangeAgreement (initializedAt i) i ops h n m
    else Agreement (initializedAt i) i ops h n

def Specials :=
  Setup.plural.Prepared ∧
  ∀ pair ∈ exceptional, ∀ (ops : Strings.Ops Unit), ops.codec = codec →
    ∀ h rules, single rules Setup.plural.slots ops h (.object Setup.plural.receiver)
      (.primitive (.number pair.1)) = some (.normal .other,h)

def Passed : Program → Prop
  | .compare range s => Compares range s
  | .special => Specials

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | compare range s =>
    have cover := data (s:=s) ok
    refine ⟨cover,?_⟩
    intro _ _ ops typed h i n atN
    have input := cover.exactInputs n atN ops typed h
    refine ⟨fun _ _ => former (ready i),?_⟩
    cases range
    · exact same (ready i) input
    · exact fun m atM => sameRange (ready i) input (cover.exactInputs m atM ops typed h)
  | special =>
    refine ⟨Setup.plural.prepared,?_⟩
    intro pair atP ops typed h rules
    have yes := (checked_all nonFinite exceptional).mp ok pair atP
    rw [nonFinite,Bool.and_eq_true,decide_eq_true_eq] at yes
    have result := scalar (i:=Setup.plural.receiver) (ops:=ops) (slots:=Setup.plural.slots)
      Setup.plural.prepared.brand
      (amount_ok (d:=.number pair.1) (a:=pair.2) (by rw [typed];exact yes.1) h) rules
    rw [result]
    cases val : pair.2 with
    | integer | negativeZero =>
      have valid := yes.2
      rw [val] at valid
      cases valid
    | infinity | nan => rfl
end JsProof.Test262.IntlPluralExact
