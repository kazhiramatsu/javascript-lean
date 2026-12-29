import Test262ProxyQuerySections

/-!
String and symbol dispatch. A numeric case literal and its string
representation are distinct operands of switch and includes. Only
string and symbol tests are permitted here, while numeric property
references on the caller side do perform ToPropertyKey.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyQuery
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open Proxies.Forward (Queries)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)

def pattern : Reader Key := fun t => do
  if let some t := take [.word "sym"] t then return (privateKey,t)
  let (s,t) ← text t
  return (.string s,t)

def arms : Nat → Reader (List (Key × V))
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (k,t) ← pattern (← take [.word "case"] t)
    let t ← take [.colon,.word "return"] t
    let (x,t) ← natural (← nonLine t)
    let (xs,t) ← arms n (← take [.semi] t)
    return ((k,num x)::xs,t)

def dispatch : Reader Trap := fun t => do
  let (method,t) ← word t
  let t ← take [.colon,.word "function",.lp,.word "_target",.comma,.word "key",.rp,.lc] t
  match method with
  | "get" =>
    let (rows,t) ← arms 5 (← take [.word "switch",.lp,.word "key",.rp,.lc] t)
    return (.switchKey rows,← take [.rc] t)
  | "has" =>
    let (names,t) ← list pattern (← nonLine (← take [.word "return"] t))
    return (.includes names,← take [.dot,.word "includes",.lp,.word "key",.rp,.semi,.rc] t)
  | _ => none

def trapped : Reader Program := fun t => do
  let (s,t) ← string t
  let t ← take [.word "Symbol",.lp,.rp,.semi] (← decl "sym" t)
  let (op,t) ← dispatch (← take [.lc,.rc,.comma,.lc] (← newProxy "target" t))
  let t ← take [.rp,.semi] (← endObj t)
  let (entry,t) ← outerLayer "proxy" "target" "get" t
  let (xs,t) ← answers {name := "proxy",symbols := true} t
  return ([s,⟨.blank,entry,xs,true,some op⟩],t)
end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.direct t <|> Read.regex t <|> Read.slots t <|> Read.trapped t | none
  return p
end JsProof.Test262.ProxyQuery
