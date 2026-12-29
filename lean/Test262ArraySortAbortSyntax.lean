import Test262ArraySortHooks
import Test262ArrayFlatObserve
import ObjectArraySortAbort

/-!
Parse a comparator that throws immediately, a sequential getter
trace, or a getter failure followed by a direct toSorted call. A
missing semicolon is accepted only across a genuine line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArraySortHooks.lexAll

structure ReaderSlot where
  logged : Nat
  returned : Nat
  deriving Lean.ToExpr, Repr

structure Observers where
  a : ReaderSlot
  b : ReaderSlot
  c : ReaderSlot
  expected : List Nat
  deriving Lean.ToExpr, Repr

structure Sequenced where
  initial : Bool
  untouched : Bool
  items : List Nat
  expected : Nat
  deriving Lean.ToExpr, Repr

inductive Program where
  | direct (x y : Nat)
  | borrowed (p : Observers)
  | repeated (p : Sequenced)
  | inherited (p : ArraySortHooks.Program) (message : Text)
  deriving Lean.ToExpr, Repr

def Program.helper : Program → Bool
  | .borrowed _ => true
  | _ => false

namespace Read

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 65535 then some (n,t) else none
  | _ => none

def endInit : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | t@(⟨.word "assert",_,true⟩::_) | t@(⟨.word "var",_,true⟩::_) => some t
  | _ => none

def triple : Reader (List Nat) := fun t => do
  let (a,t) ← nat (← take [.lb] t)
  let (b,t) ← nat (← take [.comma] t)
  let (c,t) ← nat (← take [.comma] t)
  return ([a,b,c],← take [.rb] t)

def error : Parts := [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi]
def beginThrows : Parts := [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma]
def callback : Parts := [.word "function",.lp,.rp,.lc]
def arrow : Parts := [.lp,.rp,.arrow,.lc]
def finish : Parts := [.rc,.rp,.semi,.rc,.rp,.semi]
def borrowed : Parts := [.word "Array",.dot,.word "prototype",.dot,.word "toSorted",.dot,
  .word "call",.lp,.word "arrayLike",.comma]
def object : Parts := [.word "var",.word "arrayLike",.eq,.lc,.word "length",.colon]

def direct (ts : Tokens) : Option Program := do
  let t ← take (beginThrows ++ arrow) ts
  let t ← take [.word "var",.word "myComparefn",.eq,.word "function",.lp,.word "x",
    .comma,.word "y",.rp,.lc] t
  let t ← endInit (← take (error ++ [.rc]) t)
  let (a,t) ← nat (← take [.word "var",.word "x",.eq,.lb] t)
  let (b,t) ← nat (← take [.comma] t)
  let [] ← take [.rb,.semi,.word "x",.dot,.word "sort",.lp,.word "myComparefn",
    .rp,.semi,.rc,.rp,.semi] t | none
  return .direct a b

def accessor (i : Nat) : Reader ReaderSlot := fun t => do
  let t ← take [.word "get",.decimal i,.lp,.rp,.lc,.word "getCalls",.dot,.word "push",.lp] t
  let (x,t) ← nat t
  let (y,t) ← nat (← returned (← take [.rp,.semi] t))
  return (⟨x,y⟩,← take [.semi,.rc,.comma] t)

def observers (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "getCalls",.eq,.lb,.rb,.semi] ts
  let t ← take (object ++ [.decimal 3,.comma]) t
  let (a,t) ← accessor 0 t
  let (b,t) ← accessor 1 t
  let (c,t) ← accessor 2 t
  let t ← endInit (← take [.rc] t)
  let t ← take (beginThrows ++ callback ++ borrowed ++ arrow) t
  let t ← take (error ++ finish) t
  let (expected,t) ← triple (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "getCalls",.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .borrowed ⟨a,b,c,expected⟩

def same : Parts := [.word "assert",.dot,.word "sameValue",.lp,.word "called",.comma]

def repeated (ts : Tokens) : Option Program := do
  let t ← take (object ++ [.decimal 1,.comma,.word "get",.decimal 0,.lp,.rp,.lc]) ts
  let t ← take (error ++ [.rc,.comma,.rc,.semi,.word "var",.word "called",.eq]) t
  let (initial,t) ← bool t
  let t ← take ([.semi] ++ beginThrows ++ callback ++ borrowed ++ arrow) t
  let t ← take ([.word "called",.eq,.word "true",.semi] ++ finish ++ same) t
  let (untouched,t) ← bool t
  let t ← take [.rp,.semi,.word "called",.eq,.decimal 0,.semi] t
  let (xs,t) ← triple (← take (beginThrows ++ callback) t)
  let t ← take ([.dot,.word "toSorted",.lp] ++ arrow) t
  let t ← eq3 (← take [.word "++",.word "called",.semi,.word "if",.lp,.word "called"] t)
  let t ← take ([.decimal 1,.rp,.lc] ++ error ++ [.rc] ++ finish ++ same) t
  let (expected,t) ← nat t
  let [] ← take [.rp,.semi] t | none
  return .repeated ⟨initial,untouched,xs,expected⟩

end Read
end JsProof.Test262.ArraySortAbort
