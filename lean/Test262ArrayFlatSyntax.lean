import Test262ArrayBorrow
import ObjectArrayFlatInvoke

/-!
Nested array literals, ordinary argument lists and a restricted callback grammar.
Named references are resolved against initialized bindings, with no fallback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

inductive Flavor where
  | bare | compare | strict
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Term where
  | datum (v : Datum)
  | variable (name : String)
  | emptyObject (parent : Bool)
  | array (items : Term)
  | actuals (items : Term)
  | like (length first : Term)
  | symbol | noop
  | nil | pair (head tail : Term)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Callback where
  | bound (receiver : Term)
  | pair (scale : Nat)
  | nested (scale : Nat)
  | strictThis
  | abort (count : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive First where
  | plain (value : Term)
  | mapper (body : Callback)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Style where
  | direct
  | call (receiver : Term)
  | bound (receiver : Term)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Call where
  base : Term
  style : Style
  mapped : Bool
  first : First
  thisArg : Term
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Expr where
  | literal (x : Term)
  | read (name : String) (k : Option Nat)
  | invoke (call : Call)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Step where
  | write (fresh : Bool) (name : String) (rhs : Expr)
  | discard (call : Call)
  | throws (testError : Bool) (call : Call)
  | method (mapped : Bool) (want : Text)
  | same (actual expected : Expr)
  | compare (actual expected : Expr)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  argumentsAlias : Bool
  steps : List Step
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def localName : Reader String := fun t => do
  let (x,t) ← word t
  guard (["a","b","actual","result","depthNum","expected","mapperFn","s","callcount"].contains x)
  return (x,t)

def items (read : Reader Term) (stop : KeyedTable.Read.Atom) : Nat → Reader Term
  | 0,_ => none
  | n+1,t => do
    if let some u := take [stop] t then return (.nil,u)
    let (x,t) ← read t
    if let some u := take [stop] t then return (.pair x .nil,u)
    let (tail,t) ← items read stop n (← take [.comma] t)
    return (.pair x tail,t)

def term : Nat → Reader Term
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.lb] t then
      let (xs,u) ← items (term n) .rb 12 u
      return (.array xs,u)
    if let some u := take [.word "getArgumentsObject",.lp] t then
      let (xs,u) ← items (term n) .rp 12 u
      return (.actuals xs,u)
    if let some u := take [.lc,.word "length",.colon] t then
      let (len,u) ← term n u
      let (x,u) ← term n (← take [.comma,.decimal 0,.colon] u)
      return (.like len x,← take [.comma,.rc] u <|> take [.rc] u)
    if let some u := take [.lc,.rc] t then return (.emptyObject true,u)
    if let some u := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] t then
      return (.emptyObject false,u)
    if let some u := take [.word "Symbol",.lp,.rp] t then return (.symbol,u)
    if let some u := take [.word "function",.lp,.rp,.lc,.rc] t then return (.noop,u)
    if let some u := take [.word "void",.decimal 0] t then return (.datum .undef,u)
    if let some (x,u) := value t then return (.datum x,u)
    let (x,t) ← localName t
    return (.variable x,t)

def atom := term 10

def mapperBody : Reader Callback := fun t => do
  if let some u := take [.word "function",.lp,.rp,.lc] t then
    let u ← returned u
    if let some u := take [.lb,.word "this",.rb,.semi,.rc] u then
      return (.strictThis,u)
    let (self,u) ← atom (← take [.word "this",.semi,.rc,.dot,.word "bind",.lp] u)
    return (.bound self,← take [.rp] u)
  if let some u := take [.word "function",.lp] t then
    let (x,u) ← word u
    guard (["x","e","ele"].contains x)
    let u ← take [.lb] (← returned (← take [.rp,.lc] u))
    let nested := (take [.lb] u).isSome
    let u ← if nested then take [.lb] u else take [.word x,.comma] u
    let (n,u) ← small (← take [.word x,.word "*"] u)
    let u ← if nested then take [.rb,.rb,.semi,.rc] u else take [.rb,.semi,.rc] u
    return (if nested then .nested n else .pair n,u)
  let ⟨.word "=>",_,false⟩::t ← take [.lp,.rp] t <|> take [.word "x"] t | none
  let u ← take [.lc] t
  let count := take [.word "callcount",.word "+=",.decimal 1,.semi] u
  let t ← ArrayCopy.Read.noThrowLine (count.getD u)
  let t ← take [.word "new",.word "Test262Error"] t
  return (.abort count.isSome,← take [.semi,.rc] t <|> take [.rc] t)

end Read
end JsProof.Test262.ArrayFlat
