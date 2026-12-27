import Test262GeneratorMetaLex

/-!
A Script core for §20.5, including empty classes with a default derived
constructor. The two helper profiles retain their own availability checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Helpers := GeneratorMeta.Helpers
abbrev Tokens := GeneratorMeta.Tokens
def lexAll := GeneratorMeta.lexAll

inductive Family where
  | error | eval | range | reference | syntaxError | typeError | uri
  deriving Repr, Lean.ToExpr, DecidableEq

def Family.name : Family → String
  | .error => "Error"
  | .eval => "EvalError"
  | .range => "RangeError"
  | .reference => "ReferenceError"
  | .syntaxError => "SyntaxError"
  | .typeError => "TypeError"
  | .uri => "URIError"

def Family.read : String → Option Family
  | "Error" => some .error
  | "EvalError" => some .eval
  | "RangeError" => some .range
  | "ReferenceError" => some .reference
  | "SyntaxError" => some .syntaxError
  | "TypeError" => some .typeError
  | "URIError" => some .uri
  | _ => none

theorem read_name (f : Family) : Family.read f.name = some f := by cases f <;> rfl

inductive Test where
  | tag | parent | ctor | kind | negate
  deriving Repr, Lean.ToExpr

inductive Message where
  | absent
  | undef
  | given (units : Text)
  deriving Repr, Lean.ToExpr

def Message.value : Message → Option Text
  | .absent | .undef => none
  | .given s => some s

inductive Term where
  | datum (v : Datum)
  | ref (x : String)
  | make (construct : Bool) (x : String) (message : Message)
  | field (obj : Term) (name : String)
  | inspect (test : Test) (arg : Term)
  | owns (obj : Term) (key : Text)
  | ancestor (obj child : Term)
  deriving Repr, Lean.ToExpr

structure Expect where
  expected : Option Term
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

inductive Command where
  | extend (name : String) (base : Family)
  | declare (name : String) (init : Term)
  | customize (name : String) (value : Text)
  | invoke (expr : Term)
  | same (a b : Term)
  | truth (a : Term)
  | verify (expr : Term) (key : Text) (q : Expect)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same .. | .truth .. | .verify .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ErrorFamily
