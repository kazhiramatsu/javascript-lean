import Test262AsyncEvalParamsRead
import Test262AsyncEvalParamsState

/-!
Sloppy Scripts. A non-arrow function or generator uses the shared default/arguments scoping model, but propagates an instantiation failure immediately. An arrow additionally admits a successful default, an optional closure and an observed body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
open AsyncEvalParams
abbrev Modes := Destructuring.Write.Modes
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll
abbrev Text := Values.Text
abbrev Global := AsyncEvalParams.Global

structure Arrow where
  position : Position
  text : Text
  captures : Bool
  deriving Repr, Lean.ToExpr

inductive Target where
  | ordinary (target : AsyncEvalParams.Function)
  | arrow (params : Arrow)
  deriving Repr, Lean.ToExpr

inductive Binding where
  | absent
  | function
  | lexical (initial : Text)
  | variable (initial : Text)
  deriving Repr, Lean.ToExpr

structure Block where
  binding : Binding
  typeOf : Bool
  expected : Text
  saved : Option Text
  total : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | catches (target : Target) (error : Constructor)
  | runs (params : Arrow) (body : Block)
  deriving Repr, Lean.ToExpr

def literal (s : String) : Text := (JsProof.bytes s).map Char.toNat

def Target.text : Target → Text
  | .ordinary f => f.text
  | .arrow a => a.text

def Program.target : Program → Target
  | .catches f _ => f
  | .runs a _ => .arrow a

end JsProof.Test262.SyncEvalParams
