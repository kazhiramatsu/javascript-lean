import Test262RelationOrderRules
import Test262ComputedReservedParse
import Test262ComputedAccessFlow

/-!
The supported relation tests use closed expressions, optional comma assignments and no ambient bindings beyond the pristine realm, the test harness, and a disjoint finite set of script names. Keys made by units are restricted to ASCII names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects
abbrev Token := ComputedReserved.Token
abbrev Tokens := ComputedReserved.Tokens
abbrev Tag := Runtime.Lexeme

def lex := ComputedReserved.lex
def units (s : String) : Text := (bytes s).map Char.toNat
def key (s : String) := Key.string (units s)
def text (s : String) := Objects.Value.primitive (.text (units s))
def num (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))

inductive Body where
  | empty | zero
  | throwing (s : Text)
  | field (name : String) (v : Datum)
  | param
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | literal (v : Datum)
  | name (id : String)
  | fresh (data : Option (String × Text))
  | array
  | closure (body : Body)
  | construct (callee : String)
  | apply (callee : String) (arg : Datum)
  | call (callee : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Term where
  | atom (a : Atom)
  | assign (id : String) (v thenValue : Atom)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operator where
  | member | instanceOf
  deriving Repr, DecidableEq, Lean.ToExpr

structure Binary where
  left : Term
  op : Operator
  right : Term
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Test where
  | expect (term : Binary) (answer : Bool)
  | agree (left right : Binary)
  | ownAbsent (id : String) (name : Text)
  | value (id field : String) (rhs : Atom)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Caught where
  | error (id : String)
  | string (different equal : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Statement where
  | function (id : String) (body : Body)
  | declare (id : String) (init : Option Atom)
  | put (id field : String) (rhs : Atom)
  | test (expr : Test)
  | attempt (expr : Binary) (handler : Caught)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := List Statement

/-- Names used as references or top-level bindings, disjoint from the harness
    globals and intrinsic constructors. The catch parameter e is local. -/
def localName (id : String) : Bool :=
  ["x","y","max_value","MAX_VALUE","NUMBER","OBJECT","object","__obj","__proto",
   "Robin","__my__robin","__err","err__","__t__err","err__t__","MyFunct","__my__funct",
   "__arr","__func","FACTORY","FAKEFACTORY","fakeinstance","instance","obj"].contains id

def fieldName (id : String) : Bool :=
  ["fooProp","phylum","hole","notexist","Infinity","true","undefined","null","MAX_VALUE",
   "valueOf","constructor","prototype","type","prop","name"].contains id

def display (t : Text) : Option String :=
  ["fooProp","phylum","hole","notexist","Infinity","true","undefined","null","MAX_VALUE",
   "valueOf"].find? fun s => units s == t

def root : String → Option ObjectId
  | "Object" => some 0 | "Function" => some 1 | "Array" => some 2
  | "Number" => some 3 | "String" => some 4 | "Boolean" => some 5
  | "Error" => some 6 | "TypeError" => some 7 | "ReferenceError" => some 8
  | "Math" => some 19 | "this" => some 20
  | _ => none

end JsProof.Test262.RelationOrder
