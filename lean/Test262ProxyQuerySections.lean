import Test262ProxyQueryRead

/-!
Parse each source allocation and its complete observation list.
The sibling accessor case creates a second proxy over the same
target, followed by an ordinary child. Its returned this must be
the child. Array references are legal only when that declaration
is present in the same script.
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

def one (name base : String) : Reader Entry := fun t => do
  let t ← take [.word base,.comma] (← newProxy name t)
  let (e,t) ← nullish "get" t
  return (e,← take [.rp,.semi] t)

def single (target : Target) : Reader Section := fun t => do
  let (entry,t) ← one "p" "target" t
  let (xs,t) ← answers {name := "p"} t
  return (⟨target,entry,xs,false,none⟩,t)

def direct : Reader Program := fun t => do
  let t ← decl "target" t
  if let some t := take [.word "Object",.dot,.word "create",.lp,.word "Array",.dot,
      .word "prototype",.rp,.semi] t then
    let (s,t) ← single .inheritsArray t
    return ([s],t)
  if let some t := take [.lc,.word "attr",.colon] t then
    let (n,t) ← natural t
    let (s,t) ← single (.number n) (← take [.semi] (← endObj t))
    return ([s],t)
  let t ← take [.lc,.word "get",.word "attr",.lp,.rp,.lc,.word "return"] t
  let t ← endObj (← take [.word "this",.semi,.rc] (← nonLine t))
  let (s,t) ← single .receiver (← take [.semi] t)
  let t ← take [.word "Object",.dot,.word "create",.lp,.word "new",.word "Proxy",.lp,
    .word "target",.comma,.lc,.rc,.rp,.rp,.semi] (← decl "pParent" t)
  let (later,t) ← answers {name := "pParent",sibling := true} t
  return ([{s with queries := s.queries ++ later}],t)

def nested (target : Target) (base : String) (array := false) : Reader Section := fun t => do
  let t ← take [.comma,.lc,.rc,.rp,.semi] t
  let owner := base ++ "Proxy"
  let (entry,t) ← outerLayer owner (base ++ "Target") "get" t
  let (xs,t) ← answers {name := owner,array} t
  return (⟨target,entry,xs,true,none⟩,t)

def regex : Reader Program := fun t => do
  let (literal,t) ← word (← decl "regExp" t)
  guard (literal == "/(?:)/i" || literal == "/(?:)/m")
  let t ← newProxy "regExpTarget" (← take [.semi] t)
  let (s,t) ← nested .regex "regExp" false (← take [.word "regExp"] t)
  let t ← take [.word "function",.lp] (← newProxy "functionTarget" t)
  let named := take [.word "_arg"] t
  let (f,t) ← nested (.function (if named.isSome then 1 else 0)) "function" false
    (← take [.rp,.lc,.rc] (named.getD t))
  return ([s,f],t)

def ordinary : Reader Section := fun t => do
  let t ← take [.lc,.word "get",.decimal 0,.lp,.rp,.lc,.word "return"] (← decl "plainObject" t)
  let (initial,t) ← natural (← nonLine t)
  let (n,t) ← natural (← take [.semi,.rc,.comma,.word "foo",.colon] t)
  let t ← endObj (← take [.comma,.word "set",.word "bar",.lp,.word "_value",.rp,.lc,.rc] t)
  let t ← newProxy "plainObjectTarget" (← take [.semi] t)
  nested (.slots initial n) "plainObject" false (← take [.word "plainObject"] t)

def slots : Reader Program := fun t => do
  let (s,t) ← ordinary t
  if let some t := decl "array" t then
    let (ns,t) ← list natural t
    let t ← newProxy "arrayTarget" (← take [.semi] t)
    let (a,t) ← nested (.array ns) "array" true (← take [.word "array"] t)
    return ([s,a],t)
  let (ns,t) ← list natural (← newProxy "arrayTarget" t)
  let (a,t) ← nested (.array ns) "array" false t
  return ([s,a],t)

def string : Reader Section := fun t => do
  let (s,t) ← text (← take [.word "new",.word "String",.lp] (← newProxy "stringTarget" t))
  guard (s.length ≤ 64)
  nested (.string s) "string" false (← take [.rp] t)
end Read
end JsProof.Test262.ProxyQuery
