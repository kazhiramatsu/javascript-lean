import Test262Runtime
import Test262Source

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
Synchronous binding and assignment patterns, ECMA-262 (2025)
§§8.6, 13.15, 14.3 and 15. Values in the literal grammar are exact
small nonnegative integers, booleans, UTF-16 strings, null and undefined.
An object value is a reference. Two empty arrays are not the same value.
-/
open JsProof.Values
abbrev Error := Runtime.Error

inductive Value where
  | undef | null | flag (b : Bool) | num (n : Nat) | str (s : Text) | obj (id : Nat)
  | symbol (id : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Key where
  | name (s : String)
  | index (i : Nat)
  | symbol (id : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def fieldName (x : String) : Bool :=
  (bytes x).head?.any idStart && !["__proto__", "constructor", "toString",
    "valueOf", "toLocaleString", "isPrototypeOf", "propertyIsEnumerable",
    "hasOwnProperty", "__defineGetter__", "__defineSetter__",
    "__lookupGetter__", "__lookupSetter__"].contains x

def stringName (units : Values.Text) : Option String := do
  guard (units.all (· < 128))
  let x := String.ofList (units.map Char.ofNat)
  guard (fieldName x && (bytes x).all idPart)
  return x

def stringKey (units : Values.Text) : Option Key :=
  match units with
  | [n] => if 48 ≤ n && n ≤ 57 then some (.index (n-48))
    else (stringName units).map Key.name
  | _ => (stringName units).map Key.name

end Read

inductive Atom where
  | const (v : Value)
  | read (name : String)
  deriving Repr, Lean.ToExpr

-- In a helper, a yield suspends the rest of its body. A captured name
-- always denotes a binding, never the spelling of a test or its path.
inductive Instruction where
  | bump (name : String)
  | raise (e : Error)
  | setTrue (x : String)
  | append (x : String) (value : Value)
  | pause
  | finish (v : Atom)
  deriving Repr, Lean.ToExpr

structure Routine where
  generator : Bool
  code : List Instruction
  deriving Repr, Lean.ToExpr

inductive Name where
  | inferred
  | explicit (x : String)
  | staticMethod
  deriving Repr, Lean.ToExpr

inductive FunctionKind where
  | ordinary | arrow | generator | classValue
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Setter where
  | capture (x : String)
  | raise (e : Error)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | atom (a : Atom)
  | array (xs : List Expr)
  | object (entries : List (Key × Expr))
  | getter (key : Key) (code : List Instruction) (enumerable : Bool)
  | accessor (key : Key) (get : Option (List Instruction)) (set : Setter)
  | hiddenSetter (key : Key) (setter : Setter)
  | freshSymbol
  | computedFirst (key : Expr) (v : Expr) (rest : List (Key × Expr))
  | concat (s t : Text)
  | setTrue (x : String)
  | times (x : String) (factor : Nat)
  | readProperty (x : String) (key : Key)
  | inEmpty (key : String)
  | literal (kind : FunctionKind) (name : Name)
  | invoke (name : String)
  | immediate (fn : Routine)
  | bump (name : String)
  deriving Repr, Lean.ToExpr

inductive Property where
  | key (name : Key)
  | computed (expr : Expr)
  deriving Repr, Lean.ToExpr

inductive Pattern where
  | bind (x : String)
  | member (base : Expr) (key : Property)
  | array (items : List Pattern)
  | object (items : List Pattern)
  | fallback (p : Pattern) (initializer : Expr)
  | property (key : Property) (p : Pattern)
  | hole
  | rest (p : Pattern)
  deriving Repr, Lean.ToExpr

-- A user next method can throw before it reads the counter for done.
-- The returned value, if present, is evaluated while building the result.
inductive StepResult where
  | constant (done : Bool)
  | past (limit : Nat) (valueIsCount : Bool)
  | raise (e : Error)
  deriving Repr, Lean.ToExpr

inductive ReturnExit where
  | object | other | raise (e : Error)
  deriving Repr, Lean.ToExpr

structure ReturnCode where
  counter : Option String := none
  capture : Option (String × String) := none
  exit : ReturnExit
  deriving Repr, Lean.ToExpr

-- A custom iterator may return an object with a throwing value getter.
-- The value is only read if the caller needs it and done is false.
inductive Next where
  | raise (e : Error)
  | pair (done : Bool) (value : Atom)
  | result (object : String)
  | counted (name : String) (interrupt : Option (Nat × Error)) (outcome : StepResult)
  | missing
  deriving Repr, Lean.ToExpr

inductive ReturnMethod where
  | absent
  | count (x : String)
  | raise (e : Error)
  | invalid
  | invoke (receiver : Nat) (code : ReturnCode)
  deriving Repr, Lean.ToExpr

inductive IteratorMethod where
  | raise (e : Error)
  | create (step : Next) (close : ReturnMethod)
  | forward (x : String)
  deriving Repr, Lean.ToExpr

inductive Yield where
  | atIndex (i : Nat)
  | constant (v : Value)
  deriving Repr, Lean.ToExpr

inductive ArrayMethod where
  | standard | deleted | replaced (code : List (Nat × Yield))
  deriving Repr, Lean.ToExpr

inductive Setup where
  | declare (x : String) (lexical : Bool) (value : Expr)
  | routine (x : String) (fn : Routine)
  | iterator (x : String) (method : IteratorMethod)
  | hidden (x : String) (key : Key) (v : Value)
  | arrayMethod (method : ArrayMethod)
  | advance (x : String)
  deriving Repr, Lean.ToExpr

inductive Test where
  | compare (same : Bool) (lhs : Atom) (key : Option Key) (rhs : Atom)
  | unresolved (x : String)
  | truth (x : String)
  | isArray (x : String)
  | compareArray (x : String) (rhs : List Atom)
  | property (x : String) (key : Key) (v : Value)
  | bump (x : String)
  | flag (x : String)
  | advance (x : String)
  deriving Repr, Lean.ToExpr

inductive Site where
  | declaration (lexical : Bool)
  | handler
  | loop (lexical : Bool) (counter : Option String)
  | forOf (lexical : Bool)
  | fn (kind : FunctionKind)
  | objectMethod (generator : Bool) (holder method : String)
  | classMethod (isStatic isPrivate generator : Bool)
  deriving Repr, Lean.ToExpr

def Site.generator : Site → Bool
  | .fn .generator | .objectMethod true .. | .classMethod _ _ true => true
  | _ => false

structure Program where
  setup : List Setup
  site : Site
  pattern : Pattern
  names : List String
  argument : Expr
  body : List Test
  resume : Bool
  expected : Option Error
  after : List Test
  reserved : List String := []
  deriving Repr, Lean.ToExpr

end JsProof.Test262.Destructuring
