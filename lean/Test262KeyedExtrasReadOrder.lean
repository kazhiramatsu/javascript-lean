import Test262KeyedExtrasSyntax

/-!
Parse ordered Map observations and a var-based capture loop. Names in
nested callbacks are checked against every binding they may shadow.
A pop has two field observations and consumes the topmost pair.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

namespace Read
open KeyedTable.Read (Reader take word text datum items)
open KeyedRequest.Read (name assertion)

def setup : Nat → Reader (List Cmd)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t' := take [.word "var"] t then
      if let some (_,u) := name t' then
        if (take [.eq,.lb,.rb,.semi] u).isSome then return ([],t)
    let (c,t) ← KeyedRequest.Read.command t
    guard (!c.strict)
    let (cs,t) ← setup n t
    return (c::cs,t)

def push (stack : String) : Reader String := fun t => do
  let (owner,t) ← name t
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp] t
  let (v,t) ← name t
  let (k,t) ← name (← take [.comma] t)
  guard (v != k && v != stack && k != stack)
  let t ← take [.rp,.lc,.word stack,.dot,.word "push",.lp,.lc,.word "value",.colon,.word v] t
  return (owner,← take [.comma,.word "key",.colon,.word k,.rc,.rp,.semi,.rc,.rp,.semi] t)

def field (cursor prop : String) : Reader Leaf := fun t => do
  let t ← take [.word cursor,.dot,.word prop,.comma] (← assertion t)
  let (a,t) ← KeyedRequest.Read.leaf t
  match a with
  | .literal _ | .localVar _ => return (a,← take [.rp,.semi] t)
  | _ => none

def pop (stack cursor : String) : Reader Observation := fun t => do
  let t ← take [.word cursor,.eq,.word stack,.dot,.word "pop",.lp,.rp,.semi] t
  let (v,t) ← field cursor "value" t
  let (k,t) ← field cursor "key" t
  return (⟨v,k⟩,t)

def pops (stack cursor : String) : Nat → Tokens → Option (List Observation)
  | _, [] => some []
  | 0, _ => none
  | n+1, t => do
    let (x,t) ← pop stack cursor t
    return x::(← pops stack cursor n t)

def order (t : Tokens) : Option Program := do
  let (commands,t) ← setup 32 t
  guard (commands.any Cmd.inserts)
  let (stack,t) ← name (← take [.word "var"] t)
  let (owner,t) ← push stack (← take [.eq,.lb,.rb,.semi] t)
  let t ← take [.word "var"] t
  let (cursor,_) ← name t
  guard (cursor != stack && cursor != owner && stack != owner)
  let checks ← pops stack cursor 32 t
  guard (!checks.isEmpty)
  return .order ⟨commands,owner,stack,cursor,checks⟩

def capture (t : Tokens) : Option Program := do
  let (x,t) ← name (← take [.word "for",.lp,.word "var"] t)
  let (inputs,t) ← items datum .rb 32 (← take [.word "of",.lb] t)
  guard (!inputs.isEmpty)
  let (m,t) ← name (← take [.rp,.lc,.word "var"] t)
  let (slot,t) ← name (← take [.eq,.word "new",.word "Map",.lp,.rp,.semi,.word "var"] t)
  guard (x != slot && x != m && m != slot)
  let t ← take [.semi,.word m,.dot,.word "getOrInsertComputed",.lp,.word x,.comma,
    .word "function",.lp] t
  let (arg,t) ← name t
  guard (arg != slot)
  let t ← take [.rp,.lc,.word slot,.eq,.word arg,.semi,.rc,.rp,.semi] t
  let (d,t) ← datum (← assertion t)
  let [] ← take [.comma,.word slot,.rp,.semi,.rc] t | none
  return .capture ⟨inputs,x,m,slot,d⟩

end Read
end JsProof.Test262.KeyedExtras
