import Test262ProxyUpdateSections

/-!
Record both receiver traps and their complete key sequences. Assignment
spelling is decoded separately from the expected array entries.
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

def logs (declare : Bool) (t : Tokens) : Option Tokens := do
  let start := if declare then decl else fun x => take [.word x,.eq]
  let t ← take [.lb,.rb,.semi] (← start "getOwnPropertyKeys" t)
  take [.lb,.rb,.semi] (← start "definePropertyKeys" t)

def logComparison (define : Bool) : Reader Action := fun t => do
  let x := if define then "definePropertyKeys" else "getOwnPropertyKeys"
  let (ks,t) ← list quoted (← take [.word x,.comma] (← compare t))
  return (.keys define ks,← endCheck t)

def group : Reader (List Action) := fun t => do
  let (xs,t) ← sequence (assign "p" .direct .normal) t
  let (a,t) ← logComparison false t
  let (b,t) ← logComparison true t
  return (List.append xs [a,b],t)

def handler (define : Bool) (t : Tokens) : Option Tokens := do
  let method := if define then "defineProperty" else "getOwnPropertyDescriptor"
  let log := if define then "definePropertyKeys" else "getOwnPropertyKeys"
  let withDesc (u : Tokens) := if define then take [.comma,.word "desc"] u else some u
  let t ← take [.word method,.colon,.word "function",.lp,.word "target",.comma,.word "key"] t
  let t ← take [.rp,.lc,.word log,.dot,.word "push",.lp,.word "key",.rp,.semi,.word "return"]
    (← withDesc t)
  let t ← take [.word "Reflect",.dot,.word method,.lp,.word "target",.comma,.word "key"] (← nonLine t)
  take [.rp,.semi,.rc] (← withDesc t)

def present : Reader Key := fun t => do
  if let some t := take [.word "foo"] t then return (key "foo",t)
  quoted t

def logged : Reader Program := fun t => do
  let t ← take [.lc] (← newProxy "p" (← logs true t))
  let (k,t) ← present t
  let (v,t) ← literal (← take [.colon] t)
  let t ← handler false (← take [.comma,.lc] (← endObj t))
  let t ← handler true (← take [.comma] t)
  let (xs,t) ← group (← take [.rp,.semi] (← endObj t))
  let (ys,t) ← group (← logs false t)
  return ([⟨.log k v,.absent,List.append xs (.reset :: ys),false⟩],t)
end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.logged t <|> Read.direct t <|> Read.receiver t <|>
    Read.descriptor t <|> Read.wrapped t <|> Read.counted t | none
  return p
end JsProof.Test262.ProxyUpdate
