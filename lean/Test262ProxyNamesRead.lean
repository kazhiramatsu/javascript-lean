import Test262ProxyNamesRealm
import Test262ProxyUpdateRead

/-!
Name collection through a direct or nested proxy. Script grammar limits
fresh symbols to one site per initializer, and ordinary object literal
keys cannot be the special noncomputed __proto__ form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyNames
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyUpdate.Tokens
def lexAll := ProxyUpdate.lexAll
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
open ProxyQuery (privateKey)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)

def entry (symbol : Bool) : Reader Key := fun t => do
  if let some (s,t) := text t then return (.string s,t)
  guard symbol
  return (privateKey,← take [.word "sym"] t)

def chain (base : String) : Reader Entry := fun t => do
  let t ← take [.word base,.comma,.lc,.rc,.rp,.semi] (← newProxy (base ++ "Target") t)
  outerLayer (base ++ "Proxy") (base ++ "Target") "ownKeys" t

def compareKeys (api method name : String) (t : Tokens) := do
  take [.word api,.dot,.word method,.lp,.word name,.rp,.comma] (← compare t)

def wrapper : Reader Program := fun t => do
  let t ← take [.word "Symbol",.lp,.rp,.semi] (← decl "sym" t)
  let (s,t) ← text (← take [.word "new",.word "String",.lp] (← decl "string" t))
  guard (s.length ≤ Arrays.maxLength)
  let (v,t) ← literal (← take [.rp,.semi,.word "string",.lb,.word "sym",.rb,.eq] t)
  let (method,t) ← chain "string" (← take [.semi] t)
  let (want,t) ← list (entry true) (← compareKeys "Reflect" "ownKeys" "stringProxy" t)
  return (⟨.wrapper s v,method,.reflect want,true⟩,← endCheck t)

def namedValue : Reader (Key × V) := fun t => do
  let (s,t) ← text t
  guard (s ≠ ascii "__proto__")
  let (v,t) ← literal (← take [.colon] t)
  return ((.string s,v),t)

def mixed : Reader Program := fun t => do
  let (x,t) ← literal (← take [.lc,.word "foo",.colon] (← decl "plainObject" t))
  let ((a,y),t) ← namedValue (← take [.comma] t)
  let t ← take [.comma,.word "get",.word "bar",.lp,.rp,.lc,.rc,.comma] t
  let ((b,z),t) ← namedValue t
  let (method,t) ← chain "plainObject" (← take [.semi] (← endObj t))
  let (want,t) ← list (entry false) (← compareKeys "Object" "keys" "plainObjectProxy" t)
  return (⟨.mixed a b x y z,method,.enumerable want,true⟩,← endCheck t)

def active : Reader Program := fun t => do
  let t ← take [.lb,.word "Symbol",.lp,.rp,.comma] (← decl "trapResult" t)
  let (ks,t) ← commaList (entry false) .rb 20 t
  let t ← newProxy "target" (← take [.semi] t)
  let t ← take [.lb,.rb,.comma,.lc,.word "ownKeys",.colon,.word "function",.lp,.word "_target",
    .rp,.lc,.word "return"] t
  let t ← endObj (← take [.word "trapResult",.semi,.rc] (← nonLine t))
  let (method,t) ← outerLayer "proxy" "target" "ownKeys" (← take [.rp,.semi] t)
  let t ← compareKeys "Reflect" "ownKeys" "proxy" t
  return (⟨.active (privateKey :: ks),method,.result,true⟩,← endCheck (← take [.word "trapResult"] t))

def checked (i : Nat) : Reader Text := fun t => do
  let (s,t) ← text (← take [.word "keys",.lb,.decimal i,.rb,.comma] (← same t))
  return (s,← endCheck t)

def plainPair : Reader Program := fun t => do
  let (x,t) ← literal (← take [.lc,.word "foo",.colon] (← decl "target" t))
  let (y,t) ← literal (← take [.comma,.word "bar",.colon] t)
  let (method,t) ← outerLayer "p" "target" "ownKeys" (← take [.semi] (← endObj t))
  let t ← take [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "p",.rp,.semi] (← decl "keys" t)
  let (a,t) ← checked 0 t
  let (b,t) ← checked 1 t
  let (n,t) ← natural (← take [.word "keys",.dot,.word "length",.comma] (← same t))
  return (⟨.pair x y,method,.names a b n,false⟩,← endCheck t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.wrapper t <|> Read.mixed t <|> Read.active t <|> Read.plainPair t | none
  return p
end JsProof.Test262.ProxyNames
