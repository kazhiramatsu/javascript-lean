import Test262ArrayReserveSyntax

/-!
Reject omitted counter checks, unobserved statements and other callee
or receiver names. Every length assignment precedes exactly one call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)

namespace Read

def operation : Reader Method := fun t => do
  let (name,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let t ← take [.dot,.word "call",.lp] t
  match name with
  | "map" => return (.map,t)
  | "slice" => return (.slice,t)
  | "splice" => return (.splice,t)
  | "toReversed" => return (.toReversed,t)
  | "toSorted" => return (.toSorted,t)
  | "toSpliced" => return (.toSpliced false,t)
  | "with" => return (.replace,t)
  | _ => none

def invocation (x : String) (n : Size) : Reader Call := fun t => do
  let (te,t) ← (take (raises "RangeError") t).map (fun u => (false,u)) <|>
                (take (raises "TypeError") t).map (fun u => (true,u))
  let (op,t) ← operation t
  let t ← take [.word x] t
  let (m,t) ← (match op with
    | .map => (take [.comma,.word "cb"] t).map (op,·)
    | .slice | .toSorted | .toReversed => some (op,t)
    | .splice => (take [.comma,.decimal 0] t).map (op,·)
    | .replace => (take [.comma,.decimal 0,.comma,.decimal 0] t).map (op,·)
    | .toSpliced _ => do
      let t ← take [.comma,.decimal 0,.comma,.decimal 0] t
      if let some u := take [.comma,.decimal 1] t then return (.toSpliced true,u)
      return (op,t))
  return (⟨n,m,te⟩,← take [.rp,.semi,.rc,.rp,.semi] t)

def edits (c : Call) : Bool :=
  match c.method with
  | .slice | .splice => true
  | _ => false

def plain (t : Tokens) : Option Script := do
  let (start,t) ← initCount "callCount" t
  if let some u := take (binding "obj") t then
    let (size,u) ← math (← take [.lc,.word "length",.colon] u)
    let (op,u) ← invocation "obj" size (← callback "callCount" (← take [.rc,.semi] u))
    guard (decide (op.method = .map))
    let (want,[]) ← checkCount "callCount" u | none
    return ⟨.data,⟨start,0⟩,op,[],⟨want,0⟩⟩
  let (size,t) ← math (← take (binding "maxLength") t)
  let (op,t) ← invocation "obj" size (← define (← take [.semi] t))
  guard (edits op)
  let (want,[]) ← checkCount "callCount" t | none
  return ⟨.accessor,⟨0,start⟩,op,[],⟨0,want⟩⟩

def live (t : Tokens) : Option Script := do
  let t ← take [.lb,.rb,.semi] (← take (binding "array") t)
  let (size,t) ← math (← take (binding "maxLength") t)
  let t ← take [.semi] t
  if let some (cb,t) := initCount "cbCount" t then
    let (w,t) ← initCount "setCount" t
    let (op,t) ← invocation "proxy" size (← traps "setCount" (← callback "cbCount" t))
    guard (decide (op.method = .map))
    let (wantWrite,t) ← checkCount "setCount" t
    let (wantCb,[]) ← checkCount "cbCount" t | none
    return ⟨.proxy,⟨cb,w⟩,op,[],⟨wantCb,wantWrite⟩⟩
  let (start,t) ← initCount "callCount" t
  let (op,t) ← invocation "proxy" size (← traps "callCount" t)
  guard (edits op)
  let (want,[]) ← checkCount "callCount" t | none
  return ⟨.proxy,⟨0,start⟩,op,[],⟨0,want⟩⟩

def copying (n : Size) : Reader Call := fun t => do
  let (op,t) ← invocation "arrayLike" n t
  guard (!edits op && decide (op.method ≠ .map))
  return (op,t)

def changes : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (size,t) ← power (← take [.word "arrayLike",.dot,.word "length",.eq] t)
    let (op,t) ← copying size (← take [.semi] t)
    return op :: (← changes fuel t)

def barrier (t : Tokens) : Option Script := do
  let (sz,t) ← guardedSize t
  let (op,t) ← copying sz t
  return ⟨.guarded,{},op,← changes 16 t,{}⟩

end Read

def parse (t : Tokens) : Option Script :=
  Read.plain t <|> Read.live t <|> Read.barrier t
end JsProof.Test262.ArrayReserve
