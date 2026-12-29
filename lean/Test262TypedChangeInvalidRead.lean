import Test262TypedChangeInvalidSyntax

/-!
A table enumeration via Object.entries or Object.keys. The former
always has a second section over exclusively buffer factories. The
direct and borrowed methods must agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)

def expecting (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
        .lp,.rp,.arrow,.lc] t

def borrowed (t : Tokens) : Option Tokens := do
  let t ← take [.word "TypedArray",.dot,.word "prototype",.dot] (← expecting t)
  return t

def loop : Reader Method := fun t => do
  if let some t := take [.word "keys",.lp,.word "invalidValues",.rp] t then
    let t ← take [.dot,.word "forEach",.lp,.word "desc",.arrow,.lc] t
    let t ← take [.word "invalidValues",.lb,.word "desc",.rb,.semi] (← take (binding "value") t)
    let t ← take [.word "with",.dot,.word "call",.lp,.word "value"] (← borrowed t)
    let t ← take [.comma,.decimal 0,.comma,.decimal 0,.rp,.semi,.rc,.comma] t
    return (.replace,← take [.word invalidKey,.rp,.semi,.rc,.rp,.semi] t)
  let t ← take [.word "entries",.lp,.word "invalidValues",.rp] t
  let t ← take [.dot,.word "forEach",.lp,.word "value",.arrow,.lc] t
  let (name,t) ← KeyedTable.Read.word (← borrowed t)
  let op ← match name with
    | "toSorted" => some Method.sort
    | "toReversed" => some .reverse
    | _ => none
  let t ← take [.dot,.word "call",.lp,.word "value",.lb,.decimal 1,.rb,.rp] t
  let t ← take [.semi,.rc,.comma,.word invalidEntry,.rp,.semi,.rc,.rp,.semi] t
  return (op,t)

def parse (ts : Tokens) : Option Program := do
  let (rows,t) ← table 24 (← take [.lc] (← take (binding "invalidValues") ts))
  let (op,t) ← loop (← take [.semi,.word "Object",.dot] t)
  if !op.follows then
    guard t.isEmpty
    return ⟨rows,op,0,0⟩
  let (.numeric,t) ← family t | none
  let t ← take [.word "let",.word "buffer",.eq,.word "makeCtorArg",.lp] t
  let (count,t) ← nat t
  let t ← take [.rp,.semi,.word "let",.word "sample",.eq,.word "new",.word "TA",.lp] t
  let (size,t) ← nat (← take [.word "buffer",.comma,.decimal 0,.comma] t)
  let t ← take [.rp,.semi,.word "$DETACHBUFFER",.lp,.word "sample",.dot,.word "buffer",.rp,.semi] t
  let t ← take [.word "sample",.dot,.word op.name,.lp,.rp,.semi,.rc] (← expecting t)
  let t ← take [.comma,.word detached,.rp,.semi,.rc,.comma,.word "null",.comma] t
  let t ← take [.lb,.str (ascii "arraybuffer"),.rb,.comma] t
  let [] ← take [.lb,.str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨rows,op,count,size⟩
end JsProof.Test262.TypedChangeInvalid
