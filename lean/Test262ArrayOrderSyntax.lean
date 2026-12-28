import Test262ArrayPrepareObserve
import Test262IntrinsicTypeRules
import ObjectArrayCallbackPosition

/-!
The source observes the callback sequence by updating a separate
array and explicit bindings. Keep each branch's return or store.
A second grammar checks a mutable countdown for reduceRight.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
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
open Compound.ArithmeticNumber (sum)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V

def lexAll := IteratorCells.lexAll

structure Init where
  count : Option Nat := none
  result : Option Bool := none
  marks : Bool := false
  deriving Lean.ToExpr, Repr

inductive Branch where
  | stop (ifMissing normal duplicate : Bool)
  | save (ifMissing duplicate : Bool)
  deriving Lean.ToExpr, Repr

structure Monitor where
  byType : Bool
  marker : Nat
  branch : Branch
  deriving Lean.ToExpr, Repr

inductive Observer where
  | keys (init : Init) (probe : Monitor)
  | countdown (startAccess startResult seen failed : Bool)
  deriving Lean.ToExpr, Repr

inductive Goal where
  | truth
  | same (b : Bool)
  | result
  | resultAccess
  | slots (n : Nat) (values : List (Nat × Bool))
  deriving Lean.ToExpr, Repr

structure Program where
  input : IteratorCells.Elements
  method : Method
  argument : Option Datum
  observer : Observer
  goal : Goal
  count : Option Nat
  deriving Lean.ToExpr, Repr

namespace Read

def post (op : String) : Tokens → Option Tokens
  | ⟨.word x,_,false⟩::t => if x = op then take [.semi] t else none
  | _ => none

theorem no_split_post (i : Nat) (op : String) (k : Lex.Kind) (t : Tokens) :
    post op (⟨k,i,true⟩::t) = none := by cases k <;> rfl

def initial : Nat → Init → Reader Init
  | 0,_,_ => none
  | n+1,a,t => do
    if let some u := take (binding "kIndex" ++ [.lb,.rb,.semi]) t then
      guard (!a.marks)
      return ← initial n {a with marks:=true} u
    if let some u := take (binding "called") t then
      guard a.count.isNone
      let (v,u) ← small u
      return ← initial n {a with count:=some v} (← take [.semi] u)
    if let some (b,u) := initBool "result" t then
      guard a.result.isNone
      return ← initial n {a with result:=some b} u
    guard a.marks
    return (a,t)

def missing (right : Bool) (current : Bool) : Reader Bool := fun t => do
  let prefixToken := take [.word "typeof"] t
  let t ← take [.word "kIndex",.lb,.word "idx"] (prefixToken.getD t)
  let rest : Parts := if current then [] else [if right then .plus else .minus,.decimal 1]
  let t ← eq3 (← take (rest ++ [.rb]) t)
  if prefixToken.isSome then
    return (true,← take [.str (ascii "undefined")] t)
  return (false,← take [.word "undefined"] t)

def gap (right byType : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "idx",.word "!=="] t
  let endTest : Parts := if right then [.word "arr",.dot,.word "length",.minus,.decimal 1]
    else [.decimal 0]
  let ⟨.logical .andOp,_,_⟩::t ← take endTest t | none
  let (k,t) ← missing right false t
  guard (decide (k = byType))
  take [.rp,.lc] t

def save : Reader Bool := fun t => do
  let (b,t) ← bool (← take [.word "result",.eq] t)
  return (b,← take [.semi] t)

def onError (store : Bool) := if store then save else returning
def advance (store : Bool) : Reader (Option Bool) := fun t => do
  if store then return (none,t)
  let (b,t) ← returning t
  return (some b,t)

def reverseHeader : Parts :=
  [.word "function",.word "callbackfn",.lp,.word "preVal",.comma,.word "curVal",.comma,
    .word "idx",.comma,.word "o",.rp,.lc]

def monitor (a : Init) (right fold : Bool) : Reader Monitor := fun t => do
  let t ← take (if right then reverseHeader else header fold) t
  let counter := if a.count.isSome then take [.word "called"] t >>= post "++" else some t
  let (byType,t) ← missing right true (← take [.word "if",.lp] (← counter))
  let t ← gap right byType (← take [.rp,.lc] t)
  let store := a.result.isSome
  let (f,t) ← onError store t
  let (marker,t) ← small (← take [.rc,.word "kIndex",.lb,.word "idx",.rb,.eq] t)
  let (ok,t) ← advance store (← take [.semi] t)
  let (bad,t) ← onError store (← take [.rc,.word "else",.lc] t)
  let rule := match ok with
    | none => Branch.save f bad
    | some b => .stop f b bad
  return (⟨byType,marker,rule⟩,← take [.rc,.rc] t)

end Read
end JsProof.Test262.ArrayOrder
