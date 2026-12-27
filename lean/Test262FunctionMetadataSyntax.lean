import Test262ClassForbiddenRead
import Test262DefaultsSyntax
import Test262ClassProbe

/-!
One metadata language for computed keys, object methods, ordinary and
generator functions, arrows, classes and accessor function identities.
Only empty bodies occur. Binding names and symbol descriptions are distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

abbrev Tokens := Classes.Restricted.Tokens
abbrev Tag := Classes.Restricted.Tag
abbrev lexAll := Classes.Restricted.lexAll
abbrev Formal := Defaults.Formal
abbrev JSVal := Objects.Value
abbrev Store := Classes.Store
theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := Defaults.splitBind ok

def ascii (s : String) : Text := (bytes s).map Char.toNat
def key (s : String) : Key := .string (ascii s)
def number (n : Nat) : JSVal := .primitive (.number (.ofNat n))
def textValue (t : Text) : JSVal := .primitive (.text t)

inductive Label where
  | text (s : Text)
  | computed (binding : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Role where
  | data | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Kind where
  | regular | generator | arrow | classValue
  deriving Repr, DecidableEq, Lean.ToExpr

structure FunctionValue where
  kind : Kind
  name : Option String
  parameters : List Formal
  infer : Bool := true
  deriving Repr, DecidableEq, Lean.ToExpr

structure Member where
  isStatic : Bool
  role : Role
  label : Label
  function : FunctionValue
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Creation where
  | symbol (description : Option Text)
  | object (members : List Member)
  | function (value : FunctionValue)
  | classObject (name : Option String) (constructorParams : List Formal)
      (members : List Member)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Base where
  | reference (name : String)
  | fresh (value : Creation)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Path where
  base : Base
  keys : List Label := []
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expression where
  | path (p : Path)
  | accessor (p : Path) (label : Label) (role : Role)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Binding where
  | variable | lexical | constant | declaration
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Destination where
  | plain (x : String)
  | grouped (x : String)
  | property (x key : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | text (value : Text)
  | number (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  label : Text
  value : Option Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Style where
  | expression | helper
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | declare (kind : Binding) (name : String) (init : Option Expression)
  | assign (dest : Destination) (rhs : Expression)
  | compare (style : Style) (path : Path) (value : Text)
  | verify (target : Expression) (spec : Request)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.observes (p : Program) : Bool :=
  p.commands.any fun c => match c with
    | .verify .. => true
    | _ => false
end JsProof.Test262.FunctionMetadata
