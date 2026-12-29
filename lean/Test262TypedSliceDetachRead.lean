import Test262TypedSliceDetachEffect

/-!
Preserve the expected counter values. The paired program can check
the alternate constructor on the first result or the original constructor
on the second. A shift in the expected receiver or argument count does
not fit this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family)
open TypedCallback (Parts)
open TypedCallback.Read (nat family increment finish raises same)
open TypedSpecies.Read (ctor species speciesKey box)
open KeyedTable.Read (take Reader)
open Assignments (ascii)

namespace Read

def call : Parts := [.word "sample",.dot,.word "slice",.lp]
def save : Parts := [.word "result",.eq]
def setCtor : Parts := ctor ++ [.eq,.word "ctor",.semi]
def endTest : Parts := [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
  .str (ascii "immutable"),.rb,.rp,.semi]

def observations (name : Option String) (t : Tokens) : Option Tokens := do
  let (0,t) ← nat (← take (same ++ [.word "result",.dot,.word "length",.comma]) t) | none
  let t ← finish t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "result",.dot,
    .word "buffer",.comma,.word "sample",.dot,.word "buffer"] t
  let t ← finish t
  if let some n := name then
    return ← finish (← take (same ++ [.word "result",.dot,.word "constructor",.comma,.word n]) t)
  return t

def second (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take (start 4 ++ setCtor) t
  let args := call ++ [.decimal 1,.comma,.decimal 1,.rp,.semi]
  if let some t := take (save ++ args) t then
    return (true,← observations (some "TA") t)
  return (false,← take args t)

def pair (f : Family) (t : Tokens) : Option Program := do
  let (h,t) ← record t
  let name := match h with
    | .other .. => some "Other"
    | _ => none
  let t ← take (start 0 ++ setCtor ++ save ++ call ++ [.rp,.semi]) t
  let t ← observations name t
  let t ← finish (← take (same ++ [.word "result",.comma,.word "other"]) t)
  let (first,t) ← counter t
  let (extra,t) ← second t
  let (last,t) ← counter t
  let [] ← take endTest t | none
  return ⟨f,h,some (first,extra),last⟩

def positive (f : Family) (t : Tokens) : Option Program := do
  let (h,t) ← direct t
  let t ← increment "counter" (← take (raises "TypeError") t)
  let t ← finish (← take (call ++ [.rp,.semi,.rc]) t)
  let (n,t) ← counter t
  let [] ← take endTest t | none
  return ⟨f,h,none,n⟩

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← TypedCallback.Read.family t
  let t ← take [.word "let",.word "counter",.eq,.decimal 0,.semi] t
  Read.positive f t <|> Read.pair f t
end JsProof.Test262.TypedSliceDetach
