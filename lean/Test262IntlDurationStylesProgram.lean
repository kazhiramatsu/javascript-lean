import ObjectIntlDurationEvents

/-!
Lower the two nested JS loop phases, preserving writes before each assertion and the final reset. A RangeError must be the conflict at precisely the enumerated unit, after both option reads for that unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Axis Store)
open Intl.Duration.Styles

def clockNames : List Axis := [.hours,.minutes,.seconds]
def trail : List Axis := [.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]
def numericLike : List Form := [.numeric,.twoDigit]

def predicted (k : Axis) := if clock k then Form.twoDigit else Form.numeric

def assignUnits : Form → List Axis
  | .numeric => .hours::trail
  | _ => clockNames
def checkUnits : Form → List Axis
  | .numeric => trail
  | _ => [.minutes,.seconds,.milliseconds]

structure Attempt where
  base : Form
  axis : Axis
  value : Form


def prior (a : Attempt) (two : Bool) : Form :=
  match a.axis with
  | .minutes => if two then .twoDigit else a.base
  | .microseconds | .nanoseconds => .fractional
  | _ => .twoDigit

def expected (a : Attempt) (two : Bool) : Reason :=
  .conflict a.axis (some (prior a two)) ⟨a.value,.always⟩

def through (k : Axis) : List String :=
  prelude ++ (ordered.takeWhile (fun u => u != k) ++ [k]).flatMap
    (fun u => [u.name,displayName u])

inductive Command where
  | put (k : Axis) (f : Form)
  | assertThrows (a : Attempt)


def group (f : Form) (k : Axis) : List Command :=
  (ordinary.flatMap fun x => [Command.put k x,.assertThrows ⟨f,k,x⟩]) ++ [.put k f]

def phase (f : Form) : List Command :=
  ((assignUnits f).map fun k => Command.put k f) ++ (checkUnits f).flatMap (group f)

def commands := numericLike.flatMap phase

def check (o : Object) (a : Attempt) (two : Bool) : Bool :=
  match resolve o two with
  | some ⟨names,.error e⟩ => decide (names = through a.axis ∧ e = expected a two)
  | _ => false

def run (o : Object) : List Command → Bool
  | [] => true
  | .put k f::rest => run (Intl.Digits.Access.put o (k.name,.primitive (.text (Intl.Options.ascii f.name)))) rest
  | .assertThrows a::rest => check o a false && check o a true && run o rest

def conflicts := run (Intl.Digits.Access.literal []) commands

theorem size : (commands.filter (fun c => match c with | .assertThrows _ => true | _ => false)).length = 24 ∧
    commands.length = 65 := ⟨rfl,rfl⟩

end JsProof.Test262.IntlDurationStyles
