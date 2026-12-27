import Test262ArraySearchTerm
import Test262GlobalNames
import Test262WriteSyntax

/-! A Script fragment for ordinary property descriptors. Object literal
fields carry creation order. Missing fields, explicit undefined values
and accessor functions remain separate in the tree. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DescriptorScripts
open Objects Values

abbrev V := Objects.Value
abbrev Modes := Destructuring.Write.Modes
abbrev Scalar := SearchScripts.Scalar

inductive Body where
  | empty
  | constant (x : Scalar)
  | read (name : String)
  | write (name : String)
  | observe (name : String) (key : Text)
  | store (name : String) (key : Text)
  deriving Lean.ToExpr, Repr

inductive Op where
  | define (reflect : Bool)
  | defineMany
  | create
  | descriptor
  | own | enumerable
  | extensible | prevent
  deriving Lean.ToExpr, Repr

inductive Expr where
  | scalar (x : Scalar)
  | name (id : String)
  | instance (id : String)
  | call (id : String)
  | symbol
  | opaque
  | boxed (primitive : Scalar)
  | errorBox (message : Option Text)
  | array (cells : List (Option Scalar))
  | closure (action : Body)
  | literal
  | field (prior : Expr) (key : Text) (v : Expr)
  | member (base key : Expr)
  | apply (op : Op) (base key attrs : Expr)
  | typeOf (v : Expr)
  | negative (v : Expr)
  | equal (negate : Bool) (x y : Expr)
  deriving Lean.ToExpr, Repr

def undef : Expr := .scalar (.constant .undef)
def string (units : Text) : Expr := .scalar (.constant (.text units))

inductive Action where
  | evaluate (expr : Expr)
  | write (base key value : Expr)
  | delete (base key : Expr)
  deriving Lean.ToExpr, Repr

inductive Statement where
  | declare (name : String) (rhs : Option Expr)
  | assign (name : String) (rhs : Expr)
  | act (a : Action)
  | invocation (range : Bool) (a : Action)
  | caught (requireThrow : Bool) (a : Action)
  | check (condition : Expr)
  | same (negate : Bool) (actual expected : Expr)
  | verify (base key expected : Expr) (restore : Bool)
  | enumerate (loopVar object : String) (name : Text) (flag : String)
  deriving Lean.ToExpr, Repr

-- The source lexer used for the shared assignment profile rewrites
-- unquoted '=' to '>'. A triple with gaps or a newline after return
-- cannot be used to reconstruct an operator or a return expression.
def contiguous : Lex.Tokens → Bool
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.gt,i,_⟩ :: ⟨.gt,j,_⟩ :: ⟨.gt,k,_⟩ :: xs
  | ⟨.bang,i,_⟩ :: ⟨.gt,j,_⟩ :: ⟨.gt,k,_⟩ :: xs =>
    i+1 == j && j+1 == k && contiguous xs
  | _ :: xs => contiguous xs
  | [] => true

def localName (s : String) : Bool := Realm.scriptIdentifier s

-- The fragment exposes only these two inherited methods, through
-- dedicated calls. A literal __proto__ definition is not a data field.
def ordinaryName (key : Text) : Bool :=
  !["constructor","hasOwnProperty","propertyIsEnumerable","toString","isPrototypeOf",
    "toLocaleString","valueOf","__proto__","__defineGetter__","__defineSetter__",
    "__lookupGetter__","__lookupSetter__"].any (fun s => key == Assignments.ascii s)

end JsProof.Test262.DescriptorScripts
