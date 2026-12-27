import Test262ClassRead
import Test262DefaultsParse
import Test262DefaultsEnvironment
import Test262GlobalNames
import ObjectRules

/-!
Source fragments for one class. Distinguish the outer holder receiving
the constructor from the optional inner lexical binding and the name
property assigned by ClassDefinitionEvaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

abbrev Tokens := Classes.Tokens
abbrev Kind := Classes.Kind
abbrev Reader (α : Type) := Classes.Read α
abbrev lexAll := Classes.lexAll

inductive Form where
  | declared (name : String)
  | assigned (holder : String) (name : Option String)
  deriving Repr, Lean.ToExpr

def Form.inner : Form → Option String
  | .declared x => some x
  | .assigned _ name => name

def Form.holder : Form → String
  | .declared x | .assigned x _ => x

def Form.display (f : Form) : String := f.inner.getD f.holder

inductive Probe where
  | read (name : String)
  | write (name : String) (value : Datum)
  deriving Repr, Lean.ToExpr

def Probe.name : Probe → String
  | .read x | .write x _ => x

structure Stamp where
  name : String
  probe : Probe
  deriving Repr, Lean.ToExpr

inductive Initial where
  | value (v : Datum)
  | capture (p : Probe)
  | harness
  | parent (key : String) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Binding where
  name : String
  lexical : Bool
  init : Initial
  deriving Repr, Lean.ToExpr

inductive Heritage where
  | absent
  | closures (first second : Stamp)
  | parent (name : String)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | scalar (v : Datum)
  | read (name : String)
  | receiver
  | newTarget
  | functionName
  | parent (key : String)
  | hidden (owner key : String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | assign (name : String) (value : Expr)
  | raise (name : String)
  deriving Repr, Lean.ToExpr

structure Local where
  name : String
  lexical : Bool
  value : Datum
  deriving Repr, Lean.ToExpr

structure Block where
  localBinding : Option Local
  code : List Command
  deriving Repr, Lean.ToExpr

inductive Element where
  | method (key : String) (probe : Probe)
  | block (b : Block)
  | field (key : String) (dest : Option String) (value : Expr)
  | hidden (key : String) (value : Datum)
  deriving Repr, Lean.ToExpr

inductive Path where
  | binding (name : String)
  | member (holder name : String)
  deriving Repr, Lean.ToExpr

inductive Term where
  | scalar (v : Datum)
  | read (name : String)
  | invoke (source : Path)
  deriving Repr, Lean.ToExpr

structure Query where
  typeOf : Bool
  term : Term
  deriving Repr, Lean.ToExpr

inductive Post where
  | alias (name : String) (term : Term)
  | write (name : String) (value : Datum)
  | call (source : Path)
  | same (left right : Query)
  | throws (source : Path)
  deriving Repr, Lean.ToExpr

structure Rescue where
  name : String
  dest : String
  deriving Repr, Lean.ToExpr

structure Definition where
  before : List Binding
  form : Form
  heritage : Heritage
  members : List Element
  rescue : Option Rescue
  after : List Post
  deriving Repr, Lean.ToExpr

inductive Wrapper where
  | declaration | grouped | assigned (name : String)
  deriving Repr, Lean.ToExpr

structure EarlyRead where
  form : Wrapper
  name : String
  parent : String
  deriving Repr, Lean.ToExpr

inductive Program where
  | definition (d : Definition)
  | early (probe : EarlyRead)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ClassBindings
