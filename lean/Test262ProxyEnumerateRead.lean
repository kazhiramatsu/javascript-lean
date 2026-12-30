import Test262ProxyEnumerateSetup
import Test262ProxyUpdateRead

/-!
The obsolete enumerate property contains an explicit throw. The two
loop forms and the following sequence of calls have distinct readers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEnumerate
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
open Objects.Iteration

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)

def handler (t : Tokens) : Option Tokens := do
  let t ← take [.word "target",.comma,.lc,.word "enumerate",.colon] (← newProxy "p" t)
  let t ← nonLine (← take [.word "throw"] (← func t))
  let (_,t) ← text (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← endObj (← take [.rp,.semi,.rc] t)
  take [.rp,.semi] t

def loop (name op : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lb,.rb,.semi,.word "for",.lp,.word "x",.word op,.word "p",.rp,.lc] (← decl name t)
  let t ← take [.word name,.dot,.word "push",.lp,.word "x",.rp,.semi,.rc] t
  take [.word name,.comma] (← compare t)

def actual : Reader V := fun t => do
  if let some t := take [.word "undefined"] t then return (.undef,t)
  literal t

def steps (first : Bool) : Nat → Reader (List (V × Bool))
  | 0 => fun _ => none
  | n+1 => fun t => do
    if !first && t.isEmpty then return ([],t)
    let t ← if first then decl "next" t else take [.word "next",.eq] t
    let t ← take [.word "itor",.dot,.word "next",.lp,.rp,.semi] t
    let (v,t) ← actual (← take [.word "next",.dot,.word "value",.comma] (← same t))
    let (b,t) ← IteratorZip.Read.bool
      (← take [.word "next",.dot,.word "done",.comma] (← same (← endCheck t)))
    let (xs,t) ← steps false n (← endCheck t)
    return ((v,b)::xs,t)
end Read

open KeyedTable.Read (take text)
open IteratorStream.Read (list)
open IteratorZip.Read (natural decl endCheck)
open ProxyUpdate.Read (literal)

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "x",.semi] t
  let (ns,t) ← list natural (← decl "target" t)
  let t ← Read.handler (← take [.semi] t)
  let (ks,t) ← list text (← Read.loop "forInResults" "in" t)
  let (vs,t) ← list literal (← Read.loop "forOfResults" "of" (← endCheck t))
  let t ← take [.word "p",.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.semi]
    (← decl "itor" (← endCheck t))
  let (xs,[]) ← Read.steps true 22 t | none
  return ⟨ns,ks.map Key.string,vs,xs⟩
end JsProof.Test262.ProxyEnumerate
