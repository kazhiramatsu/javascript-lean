import Test262ProxyRemoveRealm
import Test262ProxyUpdateRead

/-!
Keep the delete operator, Reflect.deleteProperty and strict callbacks
separate in the syntax tree. A false result discharges an assertion
only when the selected operation can deliver that Boolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRemove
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

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)

def expr (name : String) : Reader Key := fun t => do
  let t ← take [.word "delete",.word name] t
  if let some t := take [.dot,.word "notThere"] t then return (key "notThere",t)
  field t

def reflect (name : String) : Reader Key := fun t => do
  let (k,t) ← quoted (← take [.word "Reflect",.dot,.word "deleteProperty",.lp,.word name,.comma] t)
  return (k,← take [.rp] t)

def remove (name : String) : Reader Action := fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t then
    let t ← take [.str (ascii "use strict"),.semi] (← func t)
    let (k,t) ← expr name t
    return (.delete k .strictError,← endCheck (← take [.semi,.rc] t))
  if let some t := same t then
    if let some (k,t) := expr name t then
      let (ok,t) ← IteratorZip.Read.bool (← take [.comma] t)
      return (.delete k (.operator ok),← endCheck t)
    let (k,t) ← reflect name t
    let (ok,t) ← IteratorZip.Read.bool (← take [.comma] t)
    return (.delete k (.reflect ok),← endCheck t)
  let t ← take [.word "assert",.lp] t
  let negative := take [.bang] t
  let t := negative.getD t
  if let some (k,t) := expr name t then return (.delete k (.operator negative.isNone),← endCheck t)
  let (k,t) ← reflect name t
  return (.delete k (.reflect negative.isNone),← endCheck t)

def own (base : String) : Reader Action := fun t => do
  let t ← take [.word "assert",.lp] t
  let negative := take [.bang] t
  let t := negative.getD t
  let t ← if base == "array" then take [.word base,.dot,.word "hasOwnProperty",.lp] t
    else take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",.dot,
      .word "call",.lp,.word base,.comma] t
  let (k,t) ← quoted t
  return (.own k negative.isNone,← endCheck (← take [.rp] t))

def length : Reader Action := fun t => do
  let (n,t) ← natural (← take [.word "array",.dot,.word "length",.comma] (← same t))
  return (.length n,← endCheck t)

def calls : Reader Action := fun t => do
  let (n,t) ← natural (← take [.word "trapCalls",.comma] (← same t))
  return (.calls n,← endCheck t)

def op (name base : String) : Reader Action := fun t => do
  if let some a := remove name t then return a
  if name == "proxy" then return ← calls t
  if base == "array" then return ← own base t <|> length t
  guard (base == "plainObject" || base == "func")
  own base t

def actions (name base : String) : Nat → Reader (List Action)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some (a,t) := op name base t then
      let (xs,t) ← actions name base fuel t
      return (a::xs,t)
    return ([],t)

def sequence (name base : String) : Reader (List Action) := fun t => do
  let (xs,t) ← actions name base 12 t
  guard (!xs.isEmpty)
  return (xs,t)

end Read
end JsProof.Test262.ProxyRemove
