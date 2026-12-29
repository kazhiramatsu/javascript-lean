import Test262ProxyUpdateRead

/-!
Read the declarations, handlers, receiver expressions and complete
observations. Distinct script sections declare different targets and
proxies. They share no writable state or mutable intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyUpdate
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

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)

def direct : Reader Program := fun t => do
  let (n,t) ← natural (← take [.lc,.word "attr",.colon] (← decl "target" t))
  let (entry,t) ← outerLayer "p" "target" "set" (← take [.semi] (← endObj t))
  let (xs,t) ← sequence (op "p" "target") t
  return ([⟨.number n,entry,xs,false⟩],t)

def captured (x : String) : Reader Action := fun t => do
  let t ← take [.word "context",.comma,.word x] (← same t)
  return (.context (x == "pParent"),← endCheck t)

def receiver : Reader Program := fun t => do
  let t ← take [.word "var",.word "context",.semi] t
  let t ← take [.lc,.word "set",.word "attr",.lp,.word "val",.rp,.lc,.word "context",.eq,
    .word "this",.semi,.rc] (← decl "target" t)
  let (entry,t) ← outerLayer "p" "target" "set" (← take [.semi] (← endObj t))
  let (a,t) ← assign "p" .direct .normal t
  let (b,t) ← captured "p" t
  let t ← take [.word "Object",.dot,.word "create",.lp,.word "new",.word "Proxy",.lp,
    .word "target",.comma,.lc,.rc,.rp,.rp,.semi] (← decl "pParent" t)
  let (c,t) ← assign "pParent" .siblingChild .normal t
  let (d,t) ← captured "pParent" t
  return ([⟨.capture,entry,[a,b,c,d],false⟩],t)

def chain (base : String) (model : Model) : Reader Section := fun t => do
  let first := base ++ "Target"
  let second := base ++ "Proxy"
  let t ← take [.word base,.comma,.lc,.rc,.rp,.semi] (← newProxy first (← take [.semi] t))
  let (entry,t) ← outerLayer second first "set" t
  let (xs,t) ← sequence (op second base) t
  return (⟨model,entry,xs,true⟩,t)

def descriptor : Reader Program := fun t => do
  let t ← take [.word "var",.word "barValue",.semi] t
  let t ← take [.lc,.word "get",.word "foo",.lp,.rp,.lc,.rc,.comma,.word "set",.word "bar",
    .lp,.word "value",.rp,.lc,.word "barValue",.eq,.word "value",.semi,.rc] (← decl "plainObject" t)
  let (a,t) ← chain "plainObject" .pair (← endObj t)
  let (b,t) ← chain "regExp" .regex (← take [.word "/(?:)/g"] (← decl "regExp" t))
  return ([a,b],t)

def wrapped : Reader Program := fun t => do
  let (xs,t) ← list natural (← decl "array" t)
  let (a,t) ← chain "array" (.array xs) t
  let (s,t) ← text (← take [.word "new",.word "String",.lp] (← decl "string" t))
  guard (s.length ≤ Arrays.maxLength)
  let (b,t) ← chain "string" (.string s) (← take [.rp] t)
  return ([a,b],t)

def counted : Reader Program := fun t => do
  let (a,t) ← chain "func" .function (← take [.rc] (← func (← decl "func" t)))
  let t ← take [.decimal 0,.semi] (← decl "trapCalls" t)
  let t ← take [.lc,.rc,.comma,.lc,.word "set",.colon,.word "function",.lp,.word "_target",.comma,
    .word "key",.rp,.lc,.word "trapCalls"] (← newProxy "target" t)
  let t ← nonLine (← take [.semi,.word "return"] (← KeyedScan.postfixInc t))
  let (test,t) ← quoted (← take [.word "key",.word "==="] t)
  let t ← take [.rp,.semi] (← endObj (← take [.semi,.rc] t))
  let (entry,t) ← outerLayer "proxy" "target" "set" t
  let (xs,t) ← sequence (fun t => reflected "proxy" t <|> calls "proxy" t) t
  return ([a,⟨.count test,entry,xs,true⟩],t)

end Read
end JsProof.Test262.ProxyUpdate
