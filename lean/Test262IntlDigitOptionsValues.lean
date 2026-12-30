import Test262IntlDigitOptionsFrame

/-!
Program inputs retain the exact ordered literal properties. The parser
admits numeric data properties and the two primitive priorities here.
The currency variant also supplies style and a checked uppercase code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


open Intl.Digits (Input Limits Parts Reason check)
open Intl.Digits.Access (Entries)
open Intl.Options (ascii)
open Intl.Locales (text)

inductive End where
  | minimum | maximum
  deriving Repr, Lean.ToExpr, DecidableEq

def End.name : End → String
  | .minimum => "minimumFractionDigits"
  | .maximum => "maximumFractionDigits"

def value (n : Number) := Objects.Value.primitive (.number n)

def endpoint (side : End) (n : Number) : Entries := [(side.name,value n)]
def money (code : Text) (n : Number) : Entries :=
  [("style",text (ascii "currency")),("currency",text code),("maximumFractionDigits",value n)]

def upperCode (s : Text) :=
  decide (s.length = 3) && s.all (fun n => decide (65 ≤ n ∧ n ≤ 90))

inductive Trial where
  | limits (side : End) (accepted denied : Number)
  | amount (code : Text) (supplied : Number) (expected : Nat)
  | reject (properties : Entries) (typeError : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Program := List Trial

def normal (xs : Entries) : Bool :=
  match Intl.Digits.Access.read (Intl.Digits.Access.literal xs) with
  | none => false
  | some a => match check a .decimal with
    | .ok _ => true
    | .error _ => false

def abrupt (xs : Entries) (kind : Bool) : Bool :=
  match Intl.Digits.Access.read (Intl.Digits.Access.literal xs) with
  | none => false
  | some a => match check a .decimal with
    | .ok _ => false
    | .error r => decide (r.typeError = kind)

def Trial.valid : Trial → Bool
  | .limits side good bad => normal (endpoint side good) && abrupt (endpoint side bad) false
  | .amount code x k => upperCode code && Intl.Constraint.within 0 100 x &&
      decide (Intl.Digits.rounded x = k)
  | .reject xs kind => abrupt xs kind

def verify (xs : Program) := !xs.isEmpty && xs.all Trial.valid
end JsProof.Test262.IntlDigitOptions
