import Test262TypedCallbackSyntax
import ObjectArrayEdit

/-!
Borrowed zero-argument methods, arrays built with one object, and arrays
with a coercible join separator. Method bodies are closed expressions.
The two spellings of a method have no observable distinction here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

inductive Body where
  | give (d : Datum)
  | fresh
  | raise (s : Text)
  | sentinel
  deriving Repr, Lean.ToExpr

structure Methods where
  value : Option Body
  string : Option Body
  deriving Repr, Lean.ToExpr

inductive Op where
  | join | ends (m : ArrayEnds.Method)
  deriving Repr, Lean.ToExpr, DecidableEq

def Op.name : Op → String
  | .join => "join"
  | .ends .pop => "pop"
  | .ends .push => "push"
  | .ends .shift => "shift"
  | .ends .unshift => "unshift"

inductive Mode where
  | borrowed (m : Op)
  | separator (values : List Nat)
  | items
  deriving Repr, Lean.ToExpr

inductive Site where
  | length (m : Op) (first : Option Datum)
  | separator (empty : Bool)
  | item (stringify : Bool)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | normal (d : Datum) (excluded : Option Text)
  | agrees
  | raised (s : Text)
  | typeError (instanceOf : Bool)
  | sentinel
  deriving Repr, Lean.ToExpr

structure Trial where
  site : Site
  object : Methods
  expect : Expect
  deriving Repr, Lean.ToExpr

inductive Piece where
  | start (mode : Mode)
  | test (t : Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  mode : Mode
  tests : List Trial
  deriving Repr, Lean.ToExpr

def Mode.admits (mode : Mode) (site : Site) :=
  match mode,site with
  | .borrowed a,.length b _ => decide (a = b)
  | .separator _,.separator _ | .items,.item _ => true
  | _,_ => false

namespace Read

def op : String → Option Op
  | "join" => some .join
  | "pop" => some (.ends .pop)
  | "push" => some (.ends .push)
  | "shift" => some (.ends .shift)
  | "unshift" => some (.ends .unshift)
  | _ => none

def array : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← TypedCallback.Read.nat t
    guard (x ≤ 10)
    if let some u := take [.rp,.semi] t then return ([x],u)
    let (xs,t) ← array n (← take [.comma] t)
    return (x::xs,t)

def construct := (binding "x" : Parts) ++ [.word "new",.word "Array",.lp]

def begin (t : Tokens) : Option Piece := do
  if let some t := take (binding "obj") t then
    let (m,t) ← word (← take [.lc,.rc,.semi,.word "obj",.dot] t)
    let [] ← take [.eq,.word "Array",.dot,.word "prototype",.dot,.word m,.semi] t | none
    return .start (.borrowed (← op m))
  let (xs,[]) ← array 8 (← take construct t) | none
  guard (2 ≤ xs.length)
  return .start (.separator xs)

def body : Reader Body := fun t => do
  if let some t := take [.word "return"] t then
    if let some t := take [.lc,.rc] t then return (.fresh,t)
    let (v,t) ← datum t
    return (.give v,t)
  let t ← take [.word "throw"] t
  if let some u := take [.word "new",.word "Test262Error",.lp,.rp] t then
    return (.sentinel,u)
  let (s,t) ← text t
  return (.raise s,t)

def member : Reader (Bool × Body) := fun t => do
  let (name,t) ← word t
  guard (name == "valueOf" || name == "toString")
  let t := (take [.colon,.word "function"] t).getD t
  let (b,t) ← body (← take [.lp,.rp,.lc] t)
  return ((name == "valueOf",b),← take [.rc] ((take [.semi] t).getD t))

def methods : Reader Methods := fun t => do
  let ((first,b),t) ← member (← take [.lc] t)
  if let some t := take [.rc] t then
    return (if first then ⟨some b,none⟩ else ⟨none,some b⟩,t)
  guard first
  let ((false,c),t) ← member (← take [.comma] t) | none
  return (⟨some b,some c⟩,← take [.rc] t)

-- No accepted continuation begins with punctuation that could extend
-- the object initializer. Explicit semicolon or proven line boundary.
def terminal : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | t@(⟨.word x,_,true⟩::_) => if x == "var" || x == "assert" then some t else none
  | _ => none

end Read
end JsProof.Test262.ArrayCoercion
