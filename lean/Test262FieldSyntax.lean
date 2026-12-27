import Test262FieldLex
import Test262ClassProperties
import Test262RealmNames

/-!
Read-only variables precede a single class. The only fresh objects in
this prefix are empty function objects observable by identity. Fresh
symbols and strings participate in computed property names.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

inductive Seed where
  | text (units : Text)
  | symbol
  | function
  deriving Repr, DecidableEq, Lean.ToExpr

structure Binding where
  name : String
  seed : Seed
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Scalar where
  | literal (datum : Datum)
  | natural (n : Nat)
  | variableName (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def Scalar.datum : Scalar → Option Datum
  | .literal x => some x
  | .natural n => some (.number (.ofNat n))
  | .variableName _ => none

inductive Label where
  | text (units : Text)
  | natural (n : Nat)
  | variableName (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Item where
  isStatic : Bool
  key : Label
  value : Scalar
  deriving Repr, DecidableEq, Lean.ToExpr

structure Subject where
  pre : List Binding
  cls : String
  expression : Bool
  methods : List Element
  fields : List Item
  localVar : Option String
  deriving Repr, DecidableEq, Lean.ToExpr

def Subject.decl (s : Subject) : ClassDecl := ⟨s.cls,none,s.methods⟩

abbrev Target := WithProperties.Target

structure Reference where
  target : Target
  label : Label
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | scalar (x : Scalar)
  | read (r : Reference)
  | call (i : Invocation) (next : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Probe where
  site : Reference
  expected : Option Scalar
  enumerable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Check where
  | same (lhs rhs : Expr)
  | own (r : Reference) (expected : Bool)
  | property (p : Probe)
  deriving Repr, DecidableEq, Lean.ToExpr

def Check.descriptor : Check → Bool
  | .property _ => true
  | _ => false

structure Program where
  subject : Subject
  checks : List Check
  deriving Repr, DecidableEq, Lean.ToExpr

def units (s : String) : Text := (bytes s).map Char.toNat

def safeWord (s : String) : Bool :=
  (bytes s).all (fun c => c.toNat < 128)

/-- These primordial names must remain unobservable. The model does
    not supply the realm's Object.prototype or Function.prototype. -/
def special : List Text :=
  ["prototype","constructor","name","length","caller","arguments","__proto__",
    "toString","valueOf","apply","bind","call","isPrototypeOf","propertyIsEnumerable",
    "hasOwnProperty","toLocaleString","__defineGetter__","__defineSetter__",
    "__lookupGetter__","__lookupSetter__"].map units

def ordinary : Key → Bool
  | .string name => !special.any (fun s => s == name)
  | .symbol _ => true

def classBinding (s : String) : Bool :=
  match bytes s with
  | [] => false
  | c :: tail => 'A' ≤ c && c ≤ 'Z' && tail.all digit

end JsProof.Test262.Classes.Fields
