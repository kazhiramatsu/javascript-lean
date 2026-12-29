import Test262ProxyRemoveRead

/-!
Both declaration order and observation order are part of the certificate.
Direct deletion can be followed by a redefinition on the target. All
other objects live at separate sites without shared writable fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRemove
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward
open ProxyUpdate (StoreM Memory)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)

def redefine (name : String) : Reader Action := fun t => do
  let (k,t) ← quoted (← take [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma] t)
  let (c,t) ← IteratorZip.Read.bool (← take [.comma,.lc,.word "configurable",.colon] t)
  if let some t := take [.comma,.word "enumerable",.colon] t then
    let (e,t) ← IteratorZip.Read.bool t
    let (v,t) ← literal (← take [.comma,.word "value",.colon] t)
    let d : Properties.Fields := {configurable := some c,enumerable := some e,value := some v}
    return (.define k d,← take [.rp,.semi] (← endObj t))
  return (.define k {configurable := some c},← take [.rp,.semi] (← endObj t))

def direct : Reader Program := fun t => do
  let (n,t) ← natural (← take [.lc,.word "attr",.colon] (← decl "target" t))
  let (entry,t) ← outerLayer "p" "target" "deleteProperty" (← take [.semi] (← endObj t))
  let (a,t) ← remove "p" t
  let (b,t) ← remove "p" t
  let (k,t) ← quoted (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "target",.comma] (← same t))
  let t ← endCheck (← take [.rp,.comma,.word "undefined"] t)
  let (d,t) ← redefine "target" t
  let (last,t) ← remove "p" t
  return ([⟨.number n,entry,[a,b,.own k false,d,last],false⟩],t)

def chain (name : String) (m : Model) (before : List Action) : Reader Section := fun t => do
  let t ← take [.comma,.lc,.rc,.rp,.semi] t
  let proxy := name ++ "Proxy"
  let (entry,t) ← outerLayer proxy (name ++ "Target") "deleteProperty" t
  let (xs,t) ← sequence proxy name t
  return (⟨m,entry,List.append before xs,true⟩,t)

def reference (name : String) (m : Model) (before : List Action) : Reader Section := fun t => do
  let t ← newProxy (name ++ "Target") t
  chain name m before (← take [.word name] t)

def plainPair : Reader Program := fun t => do
  let t ← take [.lc,.word "get",.word "foo",.lp,.rp,.lc,.rc] (← decl "plainObject" t)
  let (d,t) ← redefine "plainObject" (← take [.semi] (← endObj t))
  let (a,t) ← reference "plainObject" .ordinary [d] t
  let (b,t) ← reference "func" .function [] (← take [.rc,.semi] (← func (← decl "func" t)))
  return ([a,b],t)

def builtinPair : Reader Program := fun t => do
  let (s,t) ← text (← take [.word "new",.word "String",.lp] (← newProxy "stringTarget" t))
  guard (s.length ≤ Arrays.maxLength)
  let (a,t) ← chain "string" (.string s) [] (← take [.rp] t)
  let (b,t) ← chain "regExp" .regex [] (← take [.word "/(?:)/g"] (← newProxy "regExpTarget" t))
  return ([a,b],t)

def counted : Reader Program := fun t => do
  let (ns,t) ← list natural (← decl "array" t)
  let (a,t) ← reference "array" (.array ns) [] (← take [.semi] t)
  let t ← take [.decimal 0,.semi] (← decl "trapCalls" t)
  let t ← take [.lc,.rc,.comma,.lc,.word "deleteProperty",.colon,.word "function",.lp,.word "_target",
    .comma,.word "key",.rp,.lc,.word "trapCalls"] (← newProxy "target" t)
  let t ← nonLine (← take [.semi,.word "return"] (← KeyedScan.postfixInc t))
  let (test,t) ← quoted (← take [.word "key",.word "==="] t)
  let t ← take [.rp,.semi] (← endObj (← take [.semi,.rc] t))
  let (entry,t) ← outerLayer "proxy" "target" "deleteProperty" t
  let (xs,t) ← sequence "proxy" "target" t
  return ([a,⟨.counted test,entry,xs,true⟩],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.direct t <|> Read.plainPair t <|> Read.builtinPair t <|> Read.counted t | none
  return p
end JsProof.Test262.ProxyRemove
