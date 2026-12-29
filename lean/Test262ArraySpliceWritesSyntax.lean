import Test262ArrayCreatedLoop

/-!
Two source forms observe the output of Array.prototype.splice.
The expected strings, writes, comparisons and trap names are read
from tokens. The constructor callback must return the nested proxies
on the same line as return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := KeyedScan.lexAll

structure Ordinary where
  first : Text
  second : Text
  third : Text
  inherited : Text
  inserted : Text
  afterFirst : Text
  afterSecond : Text
  afterThird : Text
  deleted : Text
  update : Nat
  expected : Nat
  owns : Bool
  deriving Lean.ToExpr, Repr

structure Trapped where
  first : Nat
  second : Nat
  expected : List Text
  deriving Lean.ToExpr, Repr

inductive Program where
  | ordinary (p : Ordinary)
  | trapped (p : Trapped)
  deriving Lean.ToExpr, Repr

def Program.logged : Program → Bool
  | .ordinary _ => false
  | .trapped _ => true

namespace Read

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 65535 then some (n,t) else none
  | _ => none

def both : Tokens → Option Tokens
  | ⟨.logical .andOp,_,_⟩::t => some t
  | _ => none

def names : Nat → Reader (List Text)
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.rb] t then return ([],u)
    let (s,t) ← text t
    if let some u := take [.rb] t then return ([s],u)
    let (xs,t) ← names n (← take [.comma] t)
    return (s::xs,t)

def proxies (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Proxy",.lp,.word "new",.word "Array",.lp,.word "len",
    .rp,.comma,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc] (← returned t)
  let t ← take [.word "get",.lp,.word "t",.comma,.word "pk",.comma,.word "r",.rp,.lc] t
  let t ← take [.word "log",.dot,.word "push",.lp,.word "pk",.rp,.semi,.rc] t
  take [.rc,.rp,.rp,.semi,.rc,.semi] t

def trapped (t : Tokens) : Option Trapped := do
  let t ← take [.word "var",.word "log",.eq,.lb,.rb,.semi,.word "var",.word "a",.eq,.lb] t
  let (first,t) ← nat t
  let (second,t) ← nat (← take [.comma] t)
  let t ← take [.rb,.semi,.word "a",.dot,.word "constructor",.eq,.lc,.rc,.semi] t
  let t ← take [.word "a",.dot,.word "constructor",.lb,.word "Symbol",.dot,
    .word "species",.rb,.eq,.word "function",.lp,.word "len",.rp,.lc] t
  let t ← take [.word "var",.word "r",.eq,.word "a",.dot,.word "splice",.lp,
    .decimal 0,.rp,.semi] (← proxies t)
  let (expected,t) ← names 20 (← take [.word "assert",.dot,.word "compareArray",.lp,.lb] t)
  let [] ← take [.comma,.word "log",.rp,.semi] t | none
  return ⟨first,second,expected⟩

def slot (name : String) (i : Nat) : Parts := [.word name,.lb,.decimal i,.rb]
def initial (name : String) : Parts := [.word "var",.word name,.eq,.word "false",.semi]
def own : Parts := [.word "newArr",.dot,.word "hasOwnProperty",.lp,.str (ascii "0"),.rp]

def claim (name : String) (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.word "assert",.lp,.word name,.comma] t)
  take [.rp,.semi] t

def asserted : Reader Bool := fun t => do
  let t ← claim "verifyValue" t
  let (v,t) ← bool (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "verifyConfigurable",.comma] t)
  let (_,t) ← text (← take [.comma] t)
  let t ← claim "verifyEnumerable" (← take [.rp,.semi] t)
  return (v,← claim "verifyWritable" t)

end Read
end JsProof.Test262.ArraySpliceWrites
