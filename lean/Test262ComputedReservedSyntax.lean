import Test262ComputedOrderStore
import Test262RuntimeLex
import ObjectDefineOwn

/-!
The uncomputed constructor is selected separately. A computed string key never counts as a constructor declaration, even when its spelling is constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedReserved
open Values (Text Datum Number)
open Objects
open Objects.Properties (Fields)
open ComputedOrder (Frame)

inductive Token where
  | standard (t : Runtime.Token)
  | notEqual
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token
abbrev Tag := Runtime.Lexeme

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,_,'!'::'='::'='::cs => do pure (.notEqual::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,t) ← Runtime.Lex.read false line c cs
    let rest ← scan n part.after t
    match part with
    | .space _ => pure rest
    | .symbol k => pure (.standard ⟨k,line⟩::rest)

def lex (s : String) : Result Tokens :=
  match scan s.utf8ByteSize true (bytes s) with
  | none => reject "unsupported-token" "computed class member"
  | some ts => .ok ts

inductive Name where
  | ctor | prototype
  deriving Repr, DecidableEq, Lean.ToExpr

def Name.units : Name → Text
  | .ctor => (bytes "constructor").map Char.toNat
  | .prototype => (bytes "prototype").map Char.toNat

def Name.key (name : Name) : Key := .string name.units

inductive Kind where
  | method (result : Option Nat)
  | getter | setter | generator
  deriving Repr, DecidableEq, Lean.ToExpr

structure Definition where
  isStatic : Bool
  name : Name
  kind : Kind
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Item where
  | constructorMethod
  | computed (d : Definition)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Test where
  | declaration
  | called (expected : Nat)
  | throws
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  binding : String
  items : List Item
  test : Test
  deriving Repr, DecidableEq, Lean.ToExpr

def others : List Item → List Definition
  | [] => []
  | .constructorMethod::tail => others tail
  | .computed d::tail => d::others tail

theorem same_ordinary_order (front back : List Item) :
    others (front ++ .constructorMethod::back) = others (front ++ back) := by
  induction front with
  | nil => rfl
  | cons i tail ih => cases i <;> simp only [List.cons_append,others,ih]

end JsProof.Test262.ComputedReserved
