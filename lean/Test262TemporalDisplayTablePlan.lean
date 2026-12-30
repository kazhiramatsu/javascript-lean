import Test262TemporalFractionalDigits

/-!
Distinguish an absent argument, an own undefined value and
an empty object or function. In the unit table, each shorthand
property refers to the current destructured value. The last call is
outside the loop and checks an actual RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)

inductive Mode where
  | auto
  | defaults
  | unbalanced
  | override (n : Nat)
  deriving Lean.ToExpr

inductive Arg where
  | inlineInput (input : Input)
  | name (id : String)
  | unit (id : String) (unit : Text)
  deriving Lean.ToExpr

structure Row where
  arg : Arg
  expected : Text
  full : Option Text
  deriving Lean.ToExpr

structure Call where
  bag : Bag
  expected : Option Text
  dest : Option String := none
  deriving Lean.ToExpr

def Call.query (c : Call) : Query := ⟨c.bag,c.expected,.direct⟩

def Call.test (v : Payload) (c : Call) := c.query.test v

def fractional (x : V) : Bag := .literal [(.fractionalSecondDigits,x)]

def number (n : Nat) : V := .primitive (.number (.ofNat n))

def overrideBag (u : Text) (n : Nat) : Bag :=
  .literal [(.fractionalSecondDigits,number n),(.smallestUnit,text u)]

def calls (m : Mode) (x : Row) : Option (List Call) :=
  match m,x.arg,x.full with
  | .override n,.unit _ u,none =>
    some [⟨overrideBag u n,some x.expected,some "string"⟩]
  | _,.unit ..,_ => none
  | .auto,_,none => some [⟨.absent,x.expected,none⟩,⟨fractional (text (ascii "auto")),x.expected,none⟩]
  | .defaults,_,none => some [⟨fractional .undef,x.expected,some "explicit"⟩,
      ⟨.literal [],x.expected,some "implicit"⟩,⟨.emptyFunction,x.expected,some "lambda"⟩]
  | .unbalanced,_,some full => some [⟨.absent,x.expected,none⟩,⟨fractional (number 9),full,none⟩,
      ⟨.literal [(.smallestUnit,text (ascii "nanoseconds"))],full,none⟩]
  | _,_,_ => none

def Row.values (x : Row) (i : ObjectId) : List V :=
  let first := match x.arg with
    | .unit _ u => text u
    | _ => Value.object i
  first :: text x.expected :: x.full.toList.map text

def Arg.evaluate (names : Names) : Arg → Option Payload
  | .inlineInput input => input.evaluate
  | .name id | .unit id _ => TemporalFractionalDigits.lookup id names

def good (f : Family) (names : Names) (m : Mode) (x : Row) :=
  (x.arg.evaluate names).any (fun v =>
    decide (v.family = f) && (calls m x).any (List.all · (Call.test v)))

abbrev Decl := String × Input

structure Program where
  family : Family
  declarations : List Decl
  loop : String
  mode : Mode
  rows : List Row
  last : Option (String × Call)
  deriving Lean.ToExpr

def bindings (f : Family) (ns : Names) : List Decl → Option Names
  | [] => some ns
  | (name,input)::rest =>
    if input.family = f ∧ TemporalFractionalDigits.lookup name ns = none then
      input.evaluate.bind (fun v => bindings f ((name,v)::ns) rest)
    else none

def tailOK (ns : Names) : Option (String × Call) → Bool
  | none => true
  | some (id,c) => (TemporalFractionalDigits.lookup id ns).any (fun v => c.test v)

def check (p : Program) :=
  decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) &&
  (bindings p.family [] p.declarations).any (fun ns =>
    p.rows.all (good p.family ns p.mode) && tailOK ns p.last)

end JsProof.Test262.TemporalDisplayTable
