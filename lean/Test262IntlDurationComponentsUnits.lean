import Test262IntlDurationComponentsTrial
import Test262NumberTextWitness

/-!
Exact source arguments and two independent public reference computations. A concatenated fraction uses the integer's canonical spelling and padStart(3,'0'), then the string path of ToIntlMathematicalValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open IntlDurationPattern (value)
open Styles (Form)

def integer (d : Fields) (k : Axis) := value d k * billion
def number (k : Axis) (style : Form) (a : Int) (bounds : Option (Nat × Nat) := none) : Piece :=
  .number ⟨ascii (singular k),style,a,false,false,bounds⟩

def standalone (d : Fields) (k : Axis) (f : Form := .short) : Group :=
  [number k f (integer d k)]

def token (v : Int) := NumberText.digits v.toNat
def small (v : Int) := decide (0 ≤ v ∧ v < 1000) &&
  NumberText.Witness.accepts (.ofInt v) (token v)
def shape (d : Fields) (keys : List Axis) :=
  decide (d.map Prod.fst = keys) && d.all (fun entry => small entry.2)

def ExactFields (d : Fields) (keys : List Axis) :=
  d.map Prod.fst = keys ∧ ∀ entry ∈ d,
    (0 ≤ entry.2 ∧ entry.2 < 1000) ∧ NumberText.render (.ofInt entry.2) = some (token entry.2)

theorem source {d keys} (ok : shape d keys = true) : ExactFields d keys := by
  rw [shape,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  intro entry mem
  have hit : small entry.2 = true := (Values.checked_all _ _).mp ok.2 entry mem
  rw [small,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨hit.1,NumberText.Witness.rendered hit.2⟩

def clockFields : List Axis := [.days,.hours,.minutes,.seconds]
def clockTrial (d : Fields) : Trial :=
  let options := [("minutes",Styles.text "numeric"),("seconds",Styles.text "numeric")]
  let clock := [number .minutes .numeric (integer d .minutes),Piece.separator [58],
    number .seconds .twoDigit (integer d .seconds)]
  ⟨.en,d,options,⟨.short,[standalone d .days,standalone d .hours,clock]⟩⟩

def checkClock (d : Fields) := shape d clockFields && verifyTrial (clockTrial d)

theorem clockedInput {d} (ok : checkClock d = true) :
    ExactFields d clockFields ∧ PassedTrial (clockTrial d) := by
  rw [checkClock,Bool.and_eq_true] at ok
  exact ⟨source ok.1,successful ok.2⟩

def fractionFields : List Axis := [.seconds,.milliseconds,.microseconds,.nanoseconds]

def pad (v : Int) := List.replicate (3-(token v).length) 48 ++ token v

def leading (micro : Bool) : Axis := if micro then .milliseconds else .microseconds
def optionName (micro : Bool) := if micro then "microseconds" else "nanoseconds"

def decimal (d : Fields) (micro : Bool) :=
  token (value d (leading micro)) ++ [46] ++
    (if micro then pad (value d .microseconds) else []) ++ pad (value d .nanoseconds)

def fractionTrial (d : Fields) (micro : Bool) (z : Int) : Trial :=
  let prefixCalls := if micro then [standalone d .seconds]
    else [standalone d .seconds,standalone d .milliseconds]
  let tail := [number (leading micro) .short z (some (0,9))]
  ⟨.en,d,[(optionName micro,Styles.text "numeric")],⟨.short,prefixCalls ++ [tail]⟩⟩

def checkFraction (d : Fields) (micro : Bool) :=
  match Helper.parsed (decimal d micro) with
  | none => false
  | some z => verifyTrial (fractionTrial d micro z)

def checkSplit (d : Fields) :=
  shape d fractionFields && checkFraction d true && checkFraction d false

def Fraction (d : Fields) (micro : Bool) :=
  ∃ z x, Intl.Round.Exact (decimal d micro) x ∧ x.places ≤ 9 ∧
    z = (if x.negative then -(↑(x.coefficient * 10^(9-x.places)) : Int)
      else ↑(x.coefficient * 10^(9-x.places))) ∧ PassedTrial (fractionTrial d micro z)

theorem fraction {d m} (ok : checkFraction d m = true) : Fraction d m := by
  rw [checkFraction] at ok
  cases read : Helper.parsed (decimal d m) with
  | none => rw [read] at ok;cases ok
  | some z =>
    rw [read] at ok
    obtain ⟨x,s,lim,v⟩ := Helper.exact read
    exact ⟨z,x,s,lim,v,successful ok⟩

theorem splitInput {d} (ok : checkSplit d = true) :
    ExactFields d fractionFields ∧ Fraction d true ∧ Fraction d false := by
  rw [checkSplit,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨source ok.1.1,fraction ok.1.2,fraction ok.2⟩

end JsProof.Test262.IntlDurationComponents
