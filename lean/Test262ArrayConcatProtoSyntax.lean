import Test262ArrayConcatItems
import Test262ArrayFormalsRealm
import Test262RegExpParse

/-!
A closed sequence of writes, deletions and comparisons. The argument
can be the original object or a fresh literal of the same family.
An unflagged RegExp has a contiguous lowercase body in this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorMutate.lexAll

inductive Kind where
  | functionObject
  | regexp
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.name : Kind → String
  | .functionObject => "fn"
  | .regexp => "re"

def Kind.intrinsic : Kind → String
  | .functionObject => "Function"
  | .regexp => "RegExp"

inductive Literal where
  | fn (params : List Formal)
  | regexp (body : String)
  deriving Repr, Lean.ToExpr

def Literal.kind : Literal → Kind
  | .fn .. => .functionObject
  | .regexp .. => .regexp

inductive Slot where
  | length
  | spread
  | index (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Ref where
  inherited : Bool
  slot : Slot
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Item where
  | subject
  | atom (x : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Check where
  fresh : Option Literal
  reversed : Bool
  answer : List Item
  deriving Repr, Lean.ToExpr

inductive Step where
  | write (r : Ref) (d : Datum)
  | erase (r : Ref)
  | test (c : Check)
  deriving Repr, Lean.ToExpr

structure Program where
  first : Literal
  body : List Step
  deriving Repr, Lean.ToExpr

namespace Read

def pattern : Reader Literal
  | ⟨.word "/",a,_⟩::⟨.word x,b,_⟩::⟨.word "/",c,_⟩::t => do
    let raw := bytes x
    guard (decide (a+1=b ∧ b+raw.length=c ∧ 0 < raw.length ∧ raw.length ≤ 16))
    guard (raw.all (fun ch => 'a' ≤ ch && ch ≤ 'z'))
    guard (RegExpSyntax.literal ("/" ++ x ++ "/")).isSome
    return (.regexp x,t)
  | _ => none

def functionValue : Reader Literal := fun t => do
  let (params,t) ← ArrayFormals.Read.params 10 (← take [.word "function",.lp] t)
  return (.fn params,← take [.lc,.rc] t)

def literal : Kind → Reader Literal
  | .functionObject => functionValue
  | .regexp => pattern

def slot : Reader Slot := fun t => do
  if let some t := take [.dot,.word "length"] t then return (.length,t)
  if let some t := take [.lb,.word "Symbol",.dot,.word "isConcatSpreadable",.rb] t then
    return (.spread,t)
  let (i,t) ← small (← take [.lb] t)
  return (.index i,← take [.rb] t)

def reference (kind : Kind) : Reader Ref := fun t => do
  let plain := take [.word kind.name] t
  let t ← plain <|> take [.word kind.intrinsic,.dot,.word "prototype"] t
  let (k,t) ← slot t
  return (⟨plain.isNone,k⟩,t)

def item (kind : Kind) : Reader Item := fun t => do
  if let some t := take [.word kind.name] t then return (.subject,t)
  if let some t := take [.word "void",.decimal 0] t then return (.atom .undef,t)
  let (x,t) ← value t
  return (.atom x,t)

def answer (kind : Kind) : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← item kind t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← answer kind n (← take [.comma] t)
    return (x::xs,t)

end Read
end JsProof.Test262.ArrayConcatProto
