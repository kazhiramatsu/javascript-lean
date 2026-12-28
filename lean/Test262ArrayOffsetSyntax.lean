import ObjectArraySearchPrelude
import ObjectArraySearchOutcome
import Test262ArrayHostCall
import Test262ArrayZeroRealm

/-!
Borrowed searches through call differ from a direct invocation on
an array literal. Preserve a separate receiver even when another
instance and a similarly spelled length appear in the same source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

def lexAll := IteratorCells.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

inductive Item where
  | atom (v : Datum)
  | target
  deriving Repr, Lean.ToExpr

structure Marks where
  numeric : Bool
  string : Bool
  reply : Text
  deriving Repr, Lean.ToExpr

inductive Size where
  | ordinary (width : Width)
  | marked (marks : Marks)
  deriving Repr, Lean.ToExpr

structure Aux where
  args : List Datum
  length : Width
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | table (target : Bool) (entries : List (Nat × Item))
  | saved (aux : Option Aux)
  | position
  deriving Repr, Lean.ToExpr

structure Trial where
  items : List Item
  method : Method
  operand : Item
  want : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  receiver : Receiver
  size : Size
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read

def widthText : Reader Text := fun t => do
  let (s,t) ← text (← returned (← take (ArrayZero.Read.own "toString") t))
  return (s,← take [.semi,.rc,.rc] t)

def width : Reader Width := fun t => do
  if let some t := take [.lb,.rb] t then return (.array,t)
  if let some (s,t) := widthText t then return (.textObject s,t)
  let (v,t) ← value t
  return (.primitive v,t)

def marked : Reader Size := fun t => do
  let (b,t) ← functionBody "toString" "toStringAccessed" (← take [.lc] t)
  let (s,t) ← text t
  let (a,t) ← functionBody "valueOf" "valueOfAccessed" (← take [.semi,.rc,.comma] t)
  return (.marked ⟨a,b,s⟩,← take [.lc,.rc,.semi,.rc,.rc] t)

def entry (target : Bool) : Reader Item := fun t => do
  if target then
    if let some t := take [.word "targetObj"] t then return (.target,t)
  let (x,t) ← value t
  return (.atom x,t)

def entries (target : Bool) : Nat → Reader (List (Nat × Item))
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.word "length",.colon] t then return ([],t)
    let (i,t) ← small t
    guard (decide (i < Arrays.maxLength))
    let (v,t) ← entry target (← take [.colon] t)
    let (rest,t) ← entries target n (← take [.comma] t)
    return ((i,v)::rest,t)

def annotations : Parts :=
  binding "toStringAccessed" ++ [.word "false",.semi] ++
    binding "valueOfAccessed" ++ [.word "false",.semi]

def query (target : Bool) : Reader Trial := fun t => do
  let (m,t) ← ArrayHost.Read.call (← take same t)
  let (v,t) ← entry target (← take [.word "obj",.comma] t)
  let (want,t) ← value (← take [.rp,.comma] t)
  return (⟨[],m,v,want⟩,← endAssertion t)

def trials (target : Bool) : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← query target t
    if t.isEmpty then return [x]
    return x::(← trials target n t)

def size (flags : Bool) : Reader Size := fun t => do
  if flags then return ← marked t
  let (w,t) ← width t
  return (.ordinary w,t)

def record (t : Tokens) : Option Program := do
  let flags := take annotations t
  let t := flags.getD t
  let alias := take (binding "targetObj" ++ [.word "this",.semi]) t
  let (xs,t) ← entries alias.isSome 15 (← take (binding "obj" ++ [.lc]) (alias.getD t))
  let (n,t) ← size flags.isSome t
  let t ← take [.rc,.semi] t
  if flags.isSome then
    let (q,t) ← query alias.isSome t
    let [] ← assertTrue "valueOfAccessed" (← assertTrue "toStringAccessed" t) | none
    return ⟨.table alias.isSome xs,n,[q]⟩
  return ⟨.table alias.isSome xs,n,← trials alias.isSome 12 t⟩

end Read
end JsProof.Test262.ArrayOffset
