import Test262PrivateGeneratorLex
import Test262DefaultsSyntax
import Test262GlobalNames

/-!
A single synchronous generator yields a literal containing suspended spread operands. The Script driver can resume the generator with literal data, values of earlier responses or named arrays. Only a one-piece array spread and straight-line object members are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

abbrev Tokens := Runtime.Tokens
abbrev Kind := Runtime.Lexeme
abbrev Reader := Defaults.Reader
abbrev V := Objects.Value

def units (s : String) : Text := (bytes s).map Char.toNat

namespace Lex

-- Neither the private marker nor the contiguous spread marker is an
-- IdentifierName. They occupy disjoint unused word encodings.
def one (n : Nat) (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  if c == '#' then
    let (id,escaped,rest) ← Classes.PrivateGenerator.identifier n cs
    guard (!escaped && Realm.scriptIdentifier id)
    return (.symbol (.word ("#" ++ id)),rest)
  if c == '.' then
    if let '.' :: '.' :: rest := cs then return (.symbol (.word "..."),rest)
  Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,rest) ← one n line c cs
    let ts ← scan n p.after rest
    return p.emit line ts

end Lex

def lexAll (body : String) : Result Tokens :=
  match Lex.scan ((bytes body).length+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "yield spread token"

inductive Piece where
  | field (key : String) (value : Datum)
  | spread (relays : Nat)
  deriving Repr, Lean.ToExpr

inductive Literal where
  | array (relays : Nat)
  | object (pieces : List Piece)
  deriving Repr, Lean.ToExpr

structure Body where
  counter : String
  amount : Nat
  literal : Literal
  deriving Repr, Lean.ToExpr

inductive Origin where
  | declaration
  | expression (self : Option String)
  | method (key : String)
  deriving Repr, Lean.ToExpr

structure ClassHome where
  name : String
  expression : Bool
  isStatic : Bool
  method : String
  deriving Repr, Lean.ToExpr

inductive Home where
  | plain (name : String) (origin : Origin)
  | extracted (owner : ClassHome) (binding : String)
  | hidden (owner : ClassHome) (label : String) (instanceName : Option String)
  deriving Repr, Lean.ToExpr

structure Definition where
  home : Home
  body : Body
  deriving Repr, Lean.ToExpr

structure Setup where
  array : Option (String × List Datum)
  reserved : Option String
  counter : String
  start : Nat
  deriving Repr, Lean.ToExpr

structure Probe where
  target : String
  prototype : Bool
  key : Text
  deriving Repr, Lean.ToExpr

inductive Access where
  | field (k : String)
  | index (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Term where
  | datum (d : Datum)
  | read (name : String) (path : List Access)
  | keyCount (name : String) (path : List Access)
  deriving Repr, Lean.ToExpr

inductive Input where
  | term (r : Term)
  | array (xs : List Datum)
  | object (entries : List (String × Datum))
  deriving Repr, Lean.ToExpr

inductive Driver where
  | ignore
  | save (declare : Bool) (name : String)
  deriving Repr, Lean.ToExpr

inductive Test where
  | same (expected : Bool) (a b : Term)
  | isArray (a : Term)
  | compareArray (a b : Term)
  | absent (p : Probe)
  deriving Repr, Lean.ToExpr

inductive Command where
  | next (target : Driver) (input : Input)
  | alias (name : String) (t : Term)
  | test (p : Test)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  definition : Definition
  before : List Probe
  iterator : String
  commands : List Command
  deriving Repr, Lean.ToExpr

theorem unpack {m : Option α} {k : α → Option β} {r}
    (ok : (m >>= k) = some r) : ∃ x, m = some x ∧ k x = some r := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem repack {m : Option α} {k : α → Option β} {r x}
    (left : m = some x) (right : k x = some r) : (m >>= k) = some r := by
  rw [left]
  exact right

theorem allowed {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by
  cases b with
  | true => rfl
  | false => cases ok
end JsProof.Test262.YieldSpread
