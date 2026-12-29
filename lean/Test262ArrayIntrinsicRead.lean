import Test262ArrayIntrinsicSyntax

/-!
The get trap receives target, key and receiver in that order and
uses the original receiver for forwarding even after revocation.
The setup, enablement and intrinsic deletion must be unique.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

namespace Read

def setup (t : Tokens) : Option Command := do
  let t ← take [.word "let",.word "revokeOnGet",.eq,.word "false",.semi] t
  let t ← take [.word "const",.word "proxyTarget",.eq,.lb,.rb,.semi] t
  let t ← take [.word "Proxy",.dot,.word "revocable",.lp,.word "proxyTarget",.comma,.lc]
    (← take (binding "proxyObj") t)
  let t ← take [.word "get",.colon,.lp,.word "target",.comma,.word "key",.comma] t
  let t ← take [.word "receiver",.rp,.arrow,.lc,.word "if",.lp,.word "revokeOnGet",.rp] t
  let t ← take [.word "revoke",.lp,.rp,.semi,.word "return",.word "Reflect",.dot,.word "get"] t
  let t ← take [.lp,.word "target",.comma,.word "key",.comma,.word "receiver",.rp,.semi] t
  let t ← take [.rc,.comma,.rc,.rp,.semi] t
  let t ← take [.word "proxyObj",.dot,.word "proxy",.semi] (← take (binding "proxy") t)
  let t ← take [.word "proxyObj",.dot,.word "revoke",.semi] (← take (binding "revoke") t)
  let [] ← take [.word "proxyTarget",.dot,.word "join",.eq,.word "undefined",.semi] t | none
  return .start

def holder (x : String) : Parts := [.word x,.dot,.word "prototype"]

def edit (t : Tokens) : Option Edit := do
  if let some t := take (holder "RegExp") t then
    let (s,t) ← text (← take [.eq] (← take tagged t))
    let [] ← take [.semi] t | none
    return .regexp s
  if let some t := take (holder "Number") t then
    let (s,t) ← text (← take [.eq,.word "Object",.lp] (← take tagged t))
    let [] ← take [.rp,.semi] t | none
    return .boxed s
  if let some t := take [.word "assert",.lp,.word "delete"] t then
    let [] ← take [.rp,.semi] (← take tagged (← take (holder "Set") t)) | none
    return .eraseSet
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] t
  if let some t := take [.word "JSON",.comma] t then
    let (s,t) ← text (← take [.comma,.lc,.word "value",.colon] (← take tag t))
    let [] ← take [.rc,.rp,.semi] t | none
    return .json s
  let t ← take tag (← take [.comma] (← take (holder "Object") t))
  let t ← take [.comma,.lc,.word "get",.colon,.lp,.rp,.arrow,.lc] t
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi] t
  let [] ← take [.rc,.rc,.rp,.semi] t | none
  return .throwing

def erase : Parts := [.word "assert",.lp,.word "delete",.word "Object",.dot,.word "prototype",
  .dot,.word "toString",.rp,.semi]

end Read

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  if let some [] := take Read.erase t then return .remove
  if let some [] := take [.word "revokeOnGet",.eq,.word "true",.semi] t then return .action .arm
  if let some e := Read.edit t then return .action (.edit e)
  return .action (← Read.setup t <|> Read.assertion t)

def collect (ready armed : Bool) : List Piece → Option (List Command)
  | [] => if ready && armed then some [] else none
  | .remove::_ => none
  | .action c::cs => do
    let (ready,armed) ← (do
      match c with
      | .start => guard (!ready);return (true,false)
      | .arm => guard (ready && !armed);return (true,true)
      | .invoke .managed _ => guard ready;return (ready,armed)
      | _ => return (ready,armed))
    return c::(← collect ready armed cs)

def grouped : List Piece → Option Program
  | .remove::xs => do return ⟨← collect false false xs⟩
  | _ => none
end JsProof.Test262.ArrayIntrinsic
