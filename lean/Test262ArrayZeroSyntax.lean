import Test262ArrayInheritedSetup
import ObjectArrayJoinDispatch

/-!
Array-like receivers whose own length hides an array prototype.
The callback can be empty, update a marker and fall through, compare
a value, or construct an array whose truthiness is tested.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Width where
  | primitive (v : Datum)
  | numberObject (n : Nat)
  | textObject (s : Text)
  | array
  deriving Lean.ToExpr, Repr

inductive Receiver where
  | child (items : IteratorCells.Elements) (width : Width)
  | literal (items : IteratorCells.Elements)
  deriving Lean.ToExpr, Repr

inductive Body where
  | empty
  | mark (enabled : Bool)
  | compare (enabled : Option Bool) (n : Nat)
  | allocate (n : Nat)
  deriving Lean.ToExpr, Repr

inductive Check where
  | arrayLength (isArray : Bool) (size : Nat)
  | array
  | marker (typeName : Text) (want : Bool)
  | truth
  deriving Lean.ToExpr, Repr

structure Program where
  receiver : Receiver
  method : Method
  start : Option Bool
  body : Body
  goal : Check
  deriving Lean.ToExpr, Repr

namespace Read

def isArray (x : String) (t : Tokens) : Option Tokens := do
  endAssertion (← take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp,.word x,.rp] t)

def sizeClaim (x : String) (t : Tokens) : Option Nat := do
  let (n,t) ← small (← take (same ++ [.word x,.dot,.word "length",.comma]) t)
  let [] ← endAssertion t | none
  return n

def call (dst obj fn : String) : Parts :=
  binding dst ++ [.word "Array",.dot,.word "prototype",.dot,.word "map",.dot,.word "call",
    .lp,.word obj,.comma,.word fn,.rp,.semi]

def proto (x : String) : Reader IteratorCells.Elements := fun t => do
  let (items,t) ← elements 18 (← take [.word "Foo",.dot,.word "prototype",.eq,.lb] t)
  let t ← take ([.semi] ++ binding x ++ [.word "new",.word "Foo",.lp,.rp,.semi]) t
  return (items,t)

def lengthAssignment (x : String) : Parts := [.word x,.dot,.word "length",.eq]
def own (name : String) : Parts :=
  [.lc,.word name,.colon,.word "function",.lp,.rp,.lc]
def objectEnd : Parts := [.semi,.rc,.rc,.semi]

def width : Reader Width := fun t => do
  if let some u := take (own "valueOf") t then
    let (n,u) ← small (← returned u)
    return (.numberObject n,← take objectEnd u)
  let (v,t) ← value t
  return (.primitive v,← take [.semi] t)

def compare : Reader (Option Bool × Body) := fun t => do
  let init := initBool "accessed" t
  let t ← take (header false) ((init.map Prod.snd).getD t)
  let result ← match init with
    | none => some (none,t)
    | some _ => do
      let (v,u) ← bool (← take [.word "accessed",.eq] t)
      pure (some v,← take [.semi] u)
  let (n,t) ← small (← take [.word "val",.word ">"] (← returned result.2))
  return ((init.map Prod.fst,.compare result.1 n),← take [.semi,.rc] t)

def explicitObject (t : Tokens) : Option Program := do
  let ((start,body),t) ← compare t
  let t ← take (binding "Foo" ++ [.word "function",.lp,.rp,.lc,.rc,.semi]) t
  let (items,t) ← proto "obj" t
  let (w,t) ← width (← take (lengthAssignment "obj") t)
  let n ← sizeClaim "testResult" (← take (call "testResult" "obj" "callbackfn") t)
  return ⟨.child items w,.map,start,body,.arrayLength false n⟩

def inheritedLength : Reader Width := fun t => do
  if let some u := take (binding "o" ++ own "toString") t then
    let (s,u) ← text (← returned u)
    return (.textObject s,← take (objectEnd ++ lengthAssignment "f" ++ [.word "o",.semi]) u)
  return (.array,← take (lengthAssignment "f" ++ [.lb,.rb,.semi]) t)

def cb : Parts := [.word "function",.word "cb",.lp,.rp,.lc,.rc]

def inheritedObject (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "Foo",.lp,.rp,.lc,.rc] t
  let (items,t) ← proto "f" t
  let (w,t) ← inheritedLength t
  let t ← take (cb ++ call "a" "f" "cb") t
  let n ← sizeClaim "a" (← isArray "a" t)
  return ⟨.child items w,.map,none,.empty,.arrayLength true n⟩

end Read
end JsProof.Test262.ArrayZero
