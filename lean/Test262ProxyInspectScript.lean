import Test262ProxyInspectDefine

/-!
Observe descriptors via forwarded own requests or the two linked
callbacks. The virtual descriptor variable has a single binding that
can be cleared by deleteProperty before the final own check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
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
open Objects.Properties (Fields)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)
open IteratorZip.Read (bool)

def outer (name : String) : Reader Entry := fun t => do
  let t ← take [.comma,.lc,.rc,.rp,.semi] t
  outerLayer (name ++ "Proxy") (name ++ "Target") "getOwnPropertyDescriptor" t

def observe : Reader Program := fun t => do
  let (n,t) ← natural (← take [.lc,.word "attr",.colon] (← decl "target" t))
  let (entry,t) ← outerLayer "p" "target" "getOwnPropertyDescriptor" (← take [.semi] (← endObj t))
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "p",.comma]
    (← decl "proxyDesc" t)
  let (k,t) ← quoted t
  let (a,t) ← equalTo "p" true (← take [.rp,.semi] t)
  let (b,t) ← property "p" true false t
  return ([⟨.number (key "attr") n,entry,[.observe k,a,b],false⟩],t)

def verify (name : String) := property name true false

def builtins : Reader Program := fun t => do
  let t ← take [.word "new",.word "String",.lp] (← newProxy "stringTarget" t)
  let (s,t) ← text t
  guard (s.length ≤ Arrays.maxLength)
  let (first,t) ← outer "string" (← take [.rp] t)
  let (a,t) ← verify "stringProxy" t
  let (b,t) ← verify "stringProxy" t
  let (second,t) ← outer "function" (← take [.rc] (← func (← newProxy "functionTarget" t)))
  let (c,t) ← verify "functionProxy" t
  return ([⟨.string s,first,[a,b],true⟩,⟨.function false,second,[c],true⟩],t)

def arrayPair : Reader Program := fun t => do
  let (ns,t) ← list natural (← newProxy "arrayTarget" t)
  let (first,t) ← outer "array" t
  let (a,t) ← verify "arrayProxy" t
  let (b,t) ← verify "arrayProxy" t
  let (second,t) ← outer "regExp" (← take [.word "/(?:)/"] (← newProxy "regExpTarget" t))
  let (c,t) ← verify "regExpProxy" t
  return ([⟨.array ns,first,[a,b],true⟩,⟨.regex,second,[c],true⟩],t)

def virtualBody (name : String) : Reader Key := fun t => do
  let t ← take [.word name,.colon,.word "function",.lp,.word "_target",.comma,.word "key",
    .rp,.lc,.word "if",.lp,.word "key",.word "==="] t
  let (k,t) ← quoted t
  return (k,← take [.rp,.lc] t)

def virtual : Reader Section := fun t => do
  let t ← take [.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.rc,.comma,.word "set",
    .colon,.word "function",.lp,.word "_value",.rp,.lc,.rc,.comma,.word "enumerable",.colon]
    (← decl "fooDescriptor" t)
  let (e,t) ← bool t
  let (c,t) ← bool (← take [.comma,.word "configurable",.colon] t)
  let t ← newProxy "target" (← take [.semi] (← endObj t))
  let (a,t) ← virtualBody "getOwnPropertyDescriptor" (← take [.lc,.rc,.comma,.lc] t)
  let t ← take [.word "fooDescriptor",.semi,.rc,.rc,.comma] (← nonLine (← take [.word "return"] t))
  let (b,t) ← virtualBody "deleteProperty" t
  let t ← take [.word "fooDescriptor",.eq,.word "undefined",.semi,.rc,.word "return"] t
  let t ← endObj (← take [.word "true",.semi,.rc] (← nonLine t))
  let (entry,t) ← outerLayer "proxy" "target" "getOwnPropertyDescriptor" (← take [.rp,.semi] t)
  let (one,t) ← property "proxy" true true t
  let (two,t) ← property "proxy" true true t
  return (⟨.virtual a b e c,entry,[one,two],true⟩,t)

def plainVirtual : Reader Program := fun t => do
  let t ← take [.lc,.word "foo",.colon] (← newProxy "plainObjectTarget" t)
  let (n,t) ← natural t
  let (entry,t) ← outer "plainObject" (← endObj t)
  let (a,t) ← verify "plainObjectProxy" t
  let (b,t) ← verify "plainObjectProxy" t
  let (v,t) ← virtual t
  return ([⟨.number (key "foo") n,entry,[a,b],true⟩,v],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.successive t <|> Read.wrapped t <|> Read.special t <|> Read.array t <|>
    Read.observe t <|> Read.builtins t <|> Read.arrayPair t <|> Read.plainVirtual t | none
  return p
end JsProof.Test262.ProxyInspect
