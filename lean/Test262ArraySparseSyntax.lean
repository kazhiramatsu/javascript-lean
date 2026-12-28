import Test262ArrayInheritedSetup
import ObjectArguments
import ObjectBoxingLaws

/-!
Sparse callback operands. Each new Object occurrence is separate.
Neither an elision nor a primitive undefined denotes a constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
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
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V

def lexAll := IteratorCells.lexAll

inductive Item where
  | atom (v : Datum)
  | emptyObject
  deriving Repr, Lean.ToExpr

structure Input where
  items : List Item
  extra : Option (Nat × Datum)
  deriving Repr, Lean.ToExpr

structure Marker where
  oldMatch : Bool
  oldCall : Bool
  onCall : Bool
  onMiss : Bool
  seeCall : Bool
  seeMatch : Bool
  deriving Repr, Lean.ToExpr

inductive Body where
  | arity (n : Nat) (yes : Bool) (otherwise : Option Bool) (goal : Datum)
  | identity (record : Marker)
  | fold (initVar : Option Bool) (seed : Option Datum)
      (right : Bool) (fallback : Bool) (goal : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  method : Method
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read

def items : Nat → Reader (List Item)
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [.rb] t then return ([],u)
    let pick := ((take [.word "new",.word "Object",.lp,.rp] t).map fun u =>
      (Item.emptyObject,u)) <|> ((value t).map fun v => (Item.atom v.1,v.2))
    let (x,t) ← pick
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← items fuel (← take [.comma] t)
    return (x::xs,t)

def array (name : String) : Reader Input := fun t => do
  let (xs,t) ← items 12 (← take (binding name ++ [.lb]) t)
  let t ← take [.semi] t
  let some u := take [.word name,.lb] t | return (⟨xs,none⟩,t)
  let (i,u) ← small u
  guard (decide (xs.length ≤ i ∧ i < Arrays.maxLength))
  let (d,u) ← value (← take [.rb,.eq] u)
  return (⟨xs,some (i,d)⟩,← take [.semi] u)

def result (t : Tokens) : Option Datum := do
  let (want,t) ← value (← take [.rp,.comma] t)
  let [] ← endAssertion t | none
  return want

def arityHeader : Parts := [.word "function",.word "callbackfn",.lp,
  .word "val",.comma,.word "Idx",.comma,.word "obj",.rp,.lc]

def arity (t : Tokens) : Option Program := do
  let t ← take (header false) t <|> take arityHeader t
  let (n,t) ← small (← eq3 (← take [.word "if",.lp,.word "arguments",.dot,.word "length"] t))
  let (yes,t) ← returning (← take [.rp] t)
  let rest ← match take [.word "else"] t with
    | none => some (none,t)
    | some u => (returning u).map fun x => (some x.1,x.2)
  let (xs,t) ← array "arr" (← take [.rc] rest.2)
  let (m,t) ← ArrayThis.Read.call (← take (same ++ [.word "arr"]) t)
  guard (decide (m = .every ∨ m = .someOf))
  return ⟨xs,m,.arity n yes rest.1 (← result t)⟩

def check (x : String) : Reader Bool := fun t => do
  let (b,t) ← bool (← take (same ++ [.word x,.comma]) t)
  return (b,← endAssertion t)

def identity (t : Tokens) : Option Program := do
  let (oldM,t) ← initBool "bPar" t
  let (oldC,t) ← initBool "bCalled" t
  let (onCall,t) ← bool (← take (header false ++ [.word "bCalled",.eq]) t)
  let (onMiss,t) ← bool (← take [.semi,.word "if",.lp,.word "obj",.lb,.word "idx",.rb,
      .word "!==",.word "val",.rp,.word "bPar",.eq] t)
  let t ← take [.semi,.rc] t
  let capture := (take (binding "srcArr") t).isSome
  let name := if capture then "srcArr" else "arr"
  let (xs,t) ← array name t
  let t ← take (if capture then binding "resArr" else []) t
  let (m,t) ← ArrayThis.Read.call (← take [.word name] t)
  guard (if capture then decide (m = .map ∨ m = .filter) else decide (m = .forEach))
  let (wantCall,t) ← check "bCalled" (← take [.rp,.semi] t)
  let (wantMatch,[]) ← check "bPar" t | none
  return ⟨xs,m,.identity ⟨oldM,oldC,onCall,onMiss,wantCall,wantMatch⟩⟩

end Read
end JsProof.Test262.ArraySparse
