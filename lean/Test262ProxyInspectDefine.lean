import Test262ProxyInspectRead

/-!
Two successive data definitions, a builtin wrapper and a regular
expression, getter installation on a null-prototype object, and the
array/inner defineProperty trap. Trap return statements keep the
original argument variables and must be on the same line.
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

def phase (trap first : Bool) : Reader (List Action) := fun t => do
  let (a,t) ← if trap then result first t else object "p" true t
  let (b,t) ← equalTo "target" false t
  let (c,t) ← property "target" false false t
  return ([a,b,c],t)

def forwarder (t : Tokens) : Option Tokens := do
  let t ← take [.word "defineProperty",.colon,.word "function",.lp,.word "t",.comma,.word "prop",
    .comma,.word "desc",.rp,.lc,.word "return"] t
  take [.word "Object",.dot,.word "defineProperty",.lp,.word "t",.comma,.word "prop",
    .comma,.word "desc",.rp,.semi,.rc] (← nonLine t)

def successive : Reader Program := fun t => do
  let t ← newProxy "p" (← take [.lc,.rc,.semi] (← decl "target" t))
  let t ← take [.word "target",.comma,.lc] t
  let handler := forwarder t
  let t ← if let some u := handler then endObj u else take [.rc] t
  let (a,t) ← phase handler.isSome true (← take [.rp,.semi] t)
  let (b,t) ← phase handler.isSome false t
  let m := if handler.isSome then Model.forward else Model.plain
  return ([⟨m,.absent,List.append a b,false⟩],t)

def wrapped : Reader Program := fun t => do
  let (s,t) ← text (← take [.word "new",.word "String",.lp] (← decl "string" t))
  guard (s.length ≤ Arrays.maxLength)
  let (outer,t) ← chain "string" "defineProperty" (← take [.rp,.semi] t)
  let (a,t) ← reflect "stringProxy" t
  let (b,t) ← member "string" t
  let (c,t) ← denied "stringProxy" t
  let t ← take [.word "Object",.dot,.word "preventExtensions",.lp,.word "string",.rp,.semi] t
  let (d,t) ← reflect "stringProxy" t
  let (entry,t) ← chain "func" "defineProperty" (← take [.rc,.semi] (← func (← decl "func" t)))
  let (e,t) ← object "funcProxy" true t
  let (f,t) ← member "func" t
  let (g,t) ← denied "funcProxy" t
  return ([⟨.string s,outer,[a,b,c,.prevent,d],true⟩,
    ⟨.function true,entry,[e,f,g],true⟩],t)

def getter : Reader (Nat × Action) := fun t => do
  let (k,t) ← head "plainObjectProxy" t
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
  let (n,t) ← natural (← nonLine t)
  let t ← take [.rp,.semi] (← endObj (← take [.semi,.rc] t))
  return ((n,.define true k {getter := some (some getterId)} .standard),t)

def special : Reader Program := fun t => do
  let t ← take [.word "Object",.dot,.word "create",.lp,.word "null",.rp,.semi] (← decl "plainObject" t)
  let (a,t) ← object "plainObject" false t
  let (entry,t) ← chain "plainObject" "defineProperty" t
  let (b,t) ← denied "plainObjectProxy" t
  let ((n,c),t) ← getter t
  let (d,t) ← member "plainObject" t
  let (e,t) ← chain "regExp" "defineProperty" (← take [.word "/(?:)/g",.semi] (← decl "regExp" t))
  let (f,t) ← reflect "regExpProxy" t
  let (k,t) ← quoted (← take [.word "verifyNotWritable",.lp,.word "regExp",.comma] t)
  return ([⟨.nullProto n,entry,[a,b,c,d],true⟩,⟨.regex,e,[f,.notWritable k],true⟩],
    ← take [.rp,.semi] t)

def calls : Reader Action := fun t => do
  let (n,t) ← natural (← take [.word "trapCalls",.comma] (← same t))
  return (.calls n,← endCheck t)

def counted : Reader Section := fun t => do
  let t ← take [.decimal 0,.semi] (← decl "trapCalls" t)
  let t ← take [.lc,.rc,.comma,.lc,.word "defineProperty",.colon,.word "function",.lp,
    .word "_target",.comma,.word "key",.rp,.lc,.word "trapCalls"] (← newProxy "target" t)
  let t ← nonLine (← take [.semi,.word "return"] (← KeyedScan.postfixInc t))
  let (test,t) ← quoted (← take [.word "key",.word "==="] t)
  let t ← take [.rp,.semi] (← endObj (← take [.semi,.rc] t))
  let (entry,t) ← outerLayer "proxy" "target" "defineProperty" t
  let (a,t) ← reflect "proxy" t
  let (b,t) ← calls t
  let (c,t) ← denied "proxy" t
  let (d,t) ← calls t
  return (⟨.count test,entry,[a,b,c,d],true⟩,t)

def array : Reader Program := fun t => do
  let (ns,t) ← list natural (← decl "array" t)
  let (entry,t) ← chain "array" "defineProperty" (← take [.semi] t)
  let (a,t) ← object "arrayProxy" true t
  let (expected,t) ← list literal (← take [.word "array",.comma] (← compare t))
  let (b,t) ← denied "arrayProxy" (← endCheck t)
  let (c,t) ← counted t
  return ([⟨.array ns,entry,[a,.array expected,b],true⟩,c],t)

end Read
end JsProof.Test262.ProxyInspect
