import Test262ArrayCoercion
import Test262ArrayCreatedSyntax
import Test262Assert
import Test262CompoundNumbers

/-!
A borrowed join, pop or shift, followed by source-level strict and
SameValue comparisons. Only the named Number construction in the same
trial may be used as the expected reference. A diagnostic throw is
parsed in full and must be unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySigned
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayCoercion (src Memory Book inert)
open Compound.ArithmeticNumber (quotient)
open KeyedTable.Read (number)

abbrev Method := ArrayCoercion.Op
abbrev Tokens := Lex.Tokens
def lexAll := ArrayCreated.lexAll

inductive Input where
  | primitive (n : Number)
  | boxed (named : Bool)
  deriving Repr, Lean.ToExpr

inductive Check where
  | same (n : Number)
  | strict (n : Number) (reciprocal : Option Number)
  | alias
  deriving Repr, Lean.ToExpr

structure Trial where
  method : Method
  length : Input
  result : Datum
  check : Check
  deriving Repr, Lean.ToExpr

inductive Piece where
  | start (m : Method)
  | test (t : Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  mode : Method
  tests : List Trial
  deriving Repr, Lean.ToExpr

namespace Read
def field : Parts := [.word "obj",.dot,.word "length"]
def boxed : Parts := [.word "new",.word "Number",.lp,.decimal 0,.rp]

def input : Reader Input := fun t => do
  if let some t := take (binding "x") t then
    let t ← take [.semi] (← take boxed t)
    return (.boxed true,← take [.eq,.word "x",.semi] (← take field t))
  let t ← take [.eq] (← take field t)
  if let some t := take boxed t then return (.boxed false,← take [.semi] t)
  let (n,t) ← number t
  return (.primitive n,← take [.semi] t)

def branch (lhs : Parts) (t : Tokens) :=
  take [.word "if",.lp] t >>= take lhs >>= take [.word "!=="]

def failure (lhs : Parts) (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp] t)
  take [.rp,.rp,.semi,.rc] (← take lhs (← take [.plus,.lp] t))

def observation (x : Input) (t : Tokens) : Option Check := do
  if let some t := take same t then
    let (n,t) ← number (← take [.comma] (← take field t))
    let [] ← finish t | none
    return .same n
  let t ← branch field t
  if let some t := take [.word "x"] t then
    let .boxed true := x | none
    let [] ← failure field t | none
    return .alias
  let (n,t) ← number t
  let t ← failure field t
  if t.isEmpty then return .strict n none
  let t ← take [.word "else",.lc] t
  let (d,t) ← number (← branch ([.decimal 1,.word "/"] ++ field) t)
  let [.mk .rc _ _] ← failure field t | none
  return .strict n (some d)

def result : Reader (Method × Parts) := fun t => do
  if let some u := take [.word "var"] t then
    let (m,u) ← word u
    guard (m == "pop" || m == "shift")
    let u ← take [.eq,.word "obj",.dot,.word m,.lp,.rp,.semi] u
    return ((← ArrayCoercion.Read.op m,[.word m]),u)
  return ((.join,[.word "obj",.dot,.word "join",.lp,.rp]),t)

def trial (t : Tokens) : Option Trial := do
  let (x,t) ← input t
  let ((op,part),t) ← result t
  let (v,t) ← datum (← branch part t)
  return ⟨op,x,v,← observation x (← failure part t)⟩

end Read

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  if let some (.start (.borrowed m)) := ArrayCoercion.Read.begin ts then
    return .start m
  return .test (← Read.trial ts)

def collect (m : Method) : List Piece → Option (List Trial)
  | [] => some []
  | .test t::xs => do
    guard (t.method = m)
    return t::(← collect m xs)
  | _ => none

def grouped (xs : List Piece) : Option Program := do
  let .start m::tests := xs | none
  guard (!tests.isEmpty)
  return ⟨m,← collect m tests⟩
end JsProof.Test262.ArraySigned
