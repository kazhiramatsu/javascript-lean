import Test262ArraySequenceSyntax
import Test262TypedCallbackSyntax
import Test262IteratorStreamSyntax

/-!
Strict and sloppy counted loops over a fresh dense array. Parse
source and reference construction separately, including each length,
loop bound and subscript offset. In particular a postfix ++ never
starts on the next line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShorten
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding finish)
open Assign (lengthKey indexKey)
open Arrays (maxLength)
open CountedLoop (value)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

structure Fixture where
  count : Nat
  short : Nat
  start : Nat
  deriving Repr, Lean.ToExpr

structure RefLoop where
  limit : Nat
  target : Nat
  offset : Nat
  deriving Repr, Lean.ToExpr

inductive Expected where
  | empty
  | localCopy (loop : RefLoop)
  | inherited (loop : RefLoop)
  deriving Repr, Lean.ToExpr

structure Trial where
  expected : Expected
  size : Nat
  target : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Fixture
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read
open ArraySequence.Read (loop)

def natural : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do
    guard (n ≤ maxLength)
    return (n,t)
  | _ => none

def shorter (x : String) : Reader Nat := fun t => do
  let (k,t) ← natural (← take [.word x,.dot,.word "length",.eq] t)
  return (k,← take [.semi] t)

def call : Parts := [.word "longDenseArray",.lp,.rp]

def functions : Reader Fixture := fun t => do
  let t ← take [.word "function"] t
  let t ← take (call ++ [.lc] ++ binding "a" ++ [.lb,.decimal 0,.rb,.semi]) t
  let (n,t) ← loop true t
  let t ← take [.word "a",.lb,.word "i",.rb,.eq,.word "i",.semi,.rc] t
  let t ← take [.word "return",.word "a",.semi,.rc] t
  let t ← take [.word "function",.word "shorten",.lp,.rp,.lc] t
  let (len,t) ← shorter "currArray" t
  let (start,t) ← natural (← take [.word "return"] t)
  return (⟨n,len,start⟩,← take [.semi,.rc] t)

def assertion (x : String) : Reader Nat := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp] t
  let (m,t) ← natural (← take [.word "currArray",.dot,.word "copyWithin",.lp] t)
  let t ← take [.comma,.lc,.word "valueOf",.colon,.word "shorten",.rc,.rp,.comma,.word x] t
  return (m,← finish t)

def expected (inherited : Bool) (x : String) : Reader RefLoop := fun t => do
  let (limit,t) ← loop true t
  let t ← take [.word x,.lb,.word "i"] t
  let (target,t) ← if inherited then some (0,t) else (take [.plus] t).bind natural
  let t ← take [.rb,.eq] t
  let t ← if inherited then
      take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "currArray",.rp] t
    else take [.word x] t
  let (offset,t) ← natural (← take [.lb,.word "i",.plus] t)
  return (⟨limit,target,offset⟩,← take [.rb,.semi,.rc] t)

def basic : Reader Trial := fun t => do
  let t ← take (binding "array") t
  let empty := take [.lb,.rb,.semi] t
  let t ← if let some rest := empty then some rest else take (call ++ [.semi]) t
  let (size,t) ← shorter "array" t
  let (ref,t) ← if empty.isSome then some (Expected.empty,t)
    else (expected false "array" t).map (fun (l,rest) => (.localCopy l,rest))
  let (k,t) ← assertion "array" (← take (binding "currArray" ++ call ++ [.semi]) t)
  return (⟨ref,size,k⟩,t)

def usingParent : Reader Trial := fun t => do
  let t ← take ([.word "currArray",.eq] ++ call ++ [.semi]) t
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "currArray",.comma] t
  let t ← take (call ++ [.rp,.semi]) t
  let (sz,t) ← shorter "array2" (← take (binding "array2" ++ call ++ [.semi]) t)
  let (ref,t) ← expected true "array2" t
  let (k,t) ← assertion "array2" t
  return (⟨.inherited ref,sz,k⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (s,t) ← Read.functions t
  let (trial,t) ← Read.basic t
  if t.isEmpty then return ⟨s,[trial]⟩
  let (last,[]) ← Read.usingParent t | none
  return ⟨s,[trial,last]⟩
end JsProof.Test262.ArrayShorten
