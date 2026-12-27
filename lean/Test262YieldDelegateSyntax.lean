import Test262YieldDelegateProtocol
import Test262DefaultsSyntax
import Test262GlobalNames

/-!
Syntax of a synchronous delegated generator Script. Object construction,
registration of Symbol.iterator, getter installation, the generator
declaration, its requests and the driver observations remain separate.
No getter or method is executed by the parser.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

abbrev Tokens := Runtime.Tokens
abbrev Reader := Defaults.Reader
abbrev Kind := Runtime.Lexeme
abbrev lexAll := Defaults.lexAll

def units (s : String) : Text := (bytes s).map Char.toNat

inductive Atom where
  | value (v : Datum)
  | name (x : String)
  deriving Repr, Lean.ToExpr

inductive Rhs where
  | atom (r : Atom)
  | receiver
  | args
  deriving Repr, Lean.ToExpr

inductive Effect where
  | count (name : String)
  | assign (target : String) (source : Rhs)
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Field × Atom)

inductive End where
  | empty
  | returned (v : Atom)
  | thrown (v : Atom)
  | fields (entries : Fields)
  | indexed (collection counter localName : String)
  deriving Repr, Lean.ToExpr

structure Code where
  parameter : Option String
  effects : List Effect
  result : End
  deriving Repr, Lean.ToExpr

inductive Member where
  | data (key : Field) (v : Atom)
  | method (key : Field) (body : Code)
  | getter (key : Field) (body : Code)
  deriving Repr, Lean.ToExpr

def Member.key : Member → Field
  | .data k _ | .method k _ | .getter k _ => k

abbrev Literal := List Member

inductive Factory where
  | literal (items : Literal)
  | returns (v : Atom)
  | throws (v : Atom)
  deriving Repr, Lean.ToExpr

inductive Source where
  | name (x : String)
  | sequence (items : List Datum)
  | text (s : Text)
  deriving Repr, Lean.ToExpr

structure Generator where
  name : String
  source : Source
  destination : Option String := none
  normal : List Effect := []
  recovery : Option (String × List Effect) := none
  cleanup : List Effect := []
  deriving Repr, Lean.ToExpr

structure Next where
  iterator : String
  method : Method
  sent : Atom
  deriving Repr, Lean.ToExpr

inductive Initial where
  | atom (a : Atom)
  | testError
  | literal (items : Literal)
  | collection (items : List Fields)
  | install (items : Literal) (key : Field) (body : Code)
  | start (fn : String)
  | request (call : Next)
  deriving Repr, Lean.ToExpr

inductive Term where
  | atom (v : Atom)
  | kind (name : String)
  | field (x : String) (k : Field)
  | constructorOf (x : String)
  | typeError
  | referenceError
  | length (x : String)
  | atIndex (x : String) (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Command where
  | reserve (xs : List String)
  | set (declare : Bool) (name : String) (init : Initial)
  | getter (name : String) (key : Field) (body : Code)
  | factory (name : String) (body : Factory)
  | update (name : String) (done : Bool)
  | define (g : Generator)
  | request (req : Next)
  | throws (req : Next)
  | same (left right : Term)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.YieldDelegate
