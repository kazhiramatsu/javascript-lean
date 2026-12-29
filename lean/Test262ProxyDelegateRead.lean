import Test262ProxyDelegateSyntax
import Test262ProxyForwardRead

/-!
Parser for ordinary and bound calls and for a two-yield
generator. The parameter, receiver, property, argument and helper
references must all resolve by their actual source spellings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyForward.Tokens
def lexAll := ProxyForward.lexAll

open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer)

def twoLayers (base inner outer method : String) : Reader Entry := fun t => do
  let t ← take [.word base,.comma,.lc,.rc,.rp,.semi] (← newProxy inner t)
  outerLayer outer inner method t

def foo : Reader Nat := fun t => do
  let (n,t) ← natural (← take [.lc,.word "foo",.colon] t)
  return (n,← endObj t)

def expected : Reader Nat := fun t => do
  let (x,t) ← natural (← take [.comma] t)
  return (x,← endCheck t)

def assertion := take [.word "assert",.lp]

def checkArray (keyName : String) : Reader (List V) := fun t => do
  let (expected,t) ← list natural (← take [.word keyName,.comma] (← compare t))
  return (expected.map num,← endCheck t)

def own : Reader Program := fun t => do
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",.semi]
    (← decl "hasOwn" t)
  let (entry,t) ← twoLayers "hasOwn" "hasOwnTarget" "hasOwnProxy" "apply" t
  let (n,t) ← foo (← decl "obj" t)
  let t ← assertion (← take [.semi] t)
  let (yes,t) ← text (← take [.word "hasOwnProxy",.dot,.word "call",.lp,.word "obj",.comma] t)
  let t ← assertion (← take [.rp,.rp,.semi] t)
  let (no,t) ← text (← take [.bang,.word "Reflect",.dot,.word "apply",.lp,.word "hasOwnProxy",
    .comma,.word "obj",.comma,.lb] t)
  return (⟨.own n yes no,entry,[flag true,flag false]⟩,← take [.rb,.rp,.rp,.semi] t)

def bound : Reader Program := fun t => do
  let t ← take [.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc,.word "return"]
    (← decl "sum" t)
  let t ← take [.word "this",.dot,.word "foo",.plus,.word "a",.plus,.word "b",
    .semi,.rc,.semi] (← nonLine t)
  let (x,t) ← foo (← take [.word "sum",.dot,.word "bind",.lp] (← decl "sumBound" t))
  let (first,t) ← natural (← take [.comma] t)
  let (entry,t) ← twoLayers "sumBound" "sumTarget" "sumProxy" "apply" (← take [.rp,.semi] t)
  let (second,t) ← natural (← take [.word "sumProxy",.lp] (← same t))
  let (a,t) ← expected (← take [.rp] t)
  let (other,t) ← foo (← take [.word "sumProxy",.dot,.word "call",.lp] (← same t))
  let (third,t) ← natural (← take [.comma] t)
  let (b,t) ← expected (← take [.rp] t)
  return (⟨.bound x first second other third,entry,[num a,num b]⟩,t)

def generator : Reader Program := fun t => do
  let t ← take [.word "function",.word "*",.lp,.word "arg",.rp,.lc,.word "yield"]
    (← decl "sum" t)
  let t ← take [.word "this",.dot,.word "foo",.semi,.word "yield"] (← nonLine t)
  let t ← take [.word "arg",.semi,.rc,.semi] (← nonLine t)
  let (entry,t) ← twoLayers "sum" "sumTarget" "sumProxy" "apply" t
  let (x,t) ← foo (← take [.word "Reflect",.dot,.word "apply",.lp,.word "sumProxy",.comma]
    (← decl "gen" t))
  let (arg,t) ← natural (← take [.comma,.lb] t)
  let t ← compare (← take [.rb,.rp,.semi] t)
  let (expected,t) ← list natural (← take [.word "Array",.dot,.word "from",.lp,.word "gen",.rp,
    .comma] t)
  return (⟨.generator x arg,entry,expected.map num⟩,← endCheck t)
end Read
end JsProof.Test262.ProxyDelegate
