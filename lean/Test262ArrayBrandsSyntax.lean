import ObjectStringEntries
import ObjectArrayVisitLimit
import ObjectTag
import Test262ArrayInheritedSetup
import Test262ArrayOrderRead

/-!
Read array methods invoked via call on a String object or JSON.
The two-predicate form uses separate declarations and requires the
same method and receiver at both sites.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

def lexAll := IteratorCells.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V

inductive Receiver where
  | boxed (content : Text) (k : Nat) (inherited : Text)
  | json (size k : Nat) (value : Datum)
  deriving Repr, Lean.ToExpr

def Receiver.length : Receiver → Nat
  | .boxed s .. => s.length
  | .json size .. => size

inductive Predicate where
  | digit (min : Nat)
  | tag (expected : Text)
  deriving Repr, Lean.ToExpr

inductive Goal where
  | result (b : Bool)
  | length (n : Nat)
  | item (k : Nat) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Probe where
  body : Predicate
  goal : Goal
  deriving Repr, Lean.ToExpr

structure Program where
  method : Method
  receiver : Receiver
  first : Probe
  second : Option Probe
  deriving Repr, Lean.ToExpr

namespace Read

def digit (x : String) : Reader Predicate := fun t => do
  let t ← take [.word "function",.word x,.lp,.word "val",.comma,
    .word "idx",.comma,.word "obj",.rp,.lc] t
  let (n,t) ← small (← take [.word "parseInt",.lp,.word "val",.comma,.decimal 10,.rp,
    .word ">"] (← returned t))
  return (.digit n,← take [.semi,.rc] t)

def boxed : Reader Receiver := fun t => do
  let (s,t) ← text (← take (binding "str" ++ [.word "new",.word "String",.lp]) t)
  let (i,t) ← small (← take [.rp,.semi,.word "String",.dot,.word "prototype",.lb] t)
  let (v,t) ← text (← take [.rb,.eq] t)
  guard (decide (s.length ≤ i))
  return (.boxed s i v,← take [.semi] t)

def call (x callback : String) : Reader Method := fun t => do
  let (m,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  return (← method m,← take [.dot,.word "call",.lp,.word x,.comma,.word callback,.rp] t)

def two (t : Tokens) : Option Program := do
  let (a,t) ← digit "callbackfn1" t
  let (b,t) ← digit "callbackfn2" t
  let (s,t) ← boxed t
  let (m,t) ← call "str" "callbackfn1" (← take [.word "assert",.lp] t)
  guard (decide (m = .every ∨ m = .someOf))
  let (other,t) ← call "str" "callbackfn2" (← take same (← endAssertion t))
  guard (decide (m = other))
  let (value,t) ← bool (← take [.comma] t)
  let [] ← endAssertion t | none
  return ⟨m,s,⟨a,.result true⟩,some ⟨b,.result value⟩⟩

def one (t : Tokens) : Option Program := do
  let (a,t) ← digit "callbackfn" t
  let (s,t) ← boxed t
  let (.map,t) ← call "str" "callbackfn" (← take (binding "testResult") t) | none
  let (n,[]) ← ArrayOrder.Read.size "testResult" (← take [.semi] t) | none
  return ⟨.map,s,⟨a,.length n⟩,none⟩

def json (t : Tokens) : Option Program := do
  let (want,t) ← text (← returned (← take (header false) t))
  let (n,t) ← small (← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp,.word "JSON",.rp,.semi,.rc,.word "JSON",.dot,.word "length",.eq]
    (← eq3 t))
  guard (decide (n ≤ Arrays.maxLength))
  let (i,t) ← small (← take [.semi,.word "JSON",.lb] t)
  let (v,t) ← value (← take [.rb,.eq] t)
  let (.filter,t) ← call "JSON" "callbackfn" (← take ([.semi] ++ binding "newArr") t) | none
  let (idx,t) ← small (← take ([.semi] ++ same ++ [.word "newArr",.lb]) t)
  let (out,t) ← value (← take [.rb,.comma] t)
  let [] ← endAssertion t | none
  return ⟨.filter,.json n i v,⟨.tag want,.item idx out⟩,none⟩

end Read

def parse (t : Tokens) := Read.two t <|> Read.one t <|> Read.json t
end JsProof.Test262.ArrayBrands
