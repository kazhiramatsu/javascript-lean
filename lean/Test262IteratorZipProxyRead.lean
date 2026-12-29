import Test262IteratorZipProxySyntax
import Test262IteratorZipTemplates
import Test262IteratorZipScript
import Test262IteratorZipGateRead

/-!
Read the actual proxy handler argument list and forwarding operation
with no alternate trap accepted. Interpolation tokens must match the
entire rendering, including the trailing brace in the keys event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

abbrev Tokens := IteratorZip.Tokens
abbrev lexAll := IteratorZip.Templates.lexAll


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod checkThis)
open KeyedTable.Read (Reader take label word text Atom datum)
open IteratorStream.Read (list commaList)
open IteratorZipGate.Read (caught loop)

def event : Reader Text := fun t => do
  let (msg,t) ← text (← push t)
  return (msg,← closePush t)

def template (s : String) (t : Tokens) : Option Tokens := do
  take [.word s,.rp,.semi] (← push t)

def answer (t : Tokens) := do nonLine (← take [.word "return"] t)

def atom : Reader V := fun t => do
  if let some u := take [.word "Symbol",.lp,.rp] t then return (.symbol 1,u)
  let (d,t) ← datum t
  return (.primitive d,t)

def bomb (name : String) (t : Tokens) := do
  let t ← nonLine (← take [.word "throw"] (← body name t))
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let t := (text t).elim t Prod.snd
  take [.rp,.semi,.rc] t

def symbolMethod := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc]
def nullObject := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp]

def start (t : Tokens) : Option Tokens := do
  let t ← bomb "next" (← take [.lc] (← decl "throwingIterator" t))
  let t ← endObj (← bomb "return" (← take [.comma] t))
  let t ← decl "iterableReturningThrowingIterator" (← take [.semi] t)
  let t ← answer (← symbolMethod (← take [.lc] t))
  take [.semi] (← endObj (← take [.word "throwingIterator",.semi,.rc] t))

def before : Reader (Bool × List V) := fun t => do
  let t ← start t
  let empty := caught false [.word "Object",.dot,.word "create",.lp,.word "null",.rp] t
  let (keyed,t) ← staticMethod (empty.getD t)
  guard (keyed = empty.isNone)
  let t ← if keyed then do
      endObj (← take [.lc,.word "a",.colon,.word "throwingIterator",.comma,.word "b",
        .colon,.word "iterableReturningThrowingIterator"] t)
    else do
      let u ← take [.lb,.word "throwingIterator",.comma,.word "iterableReturningThrowingIterator"] t
      take [.rb] ((take [.comma] u).getD u)
  let (bad,t) ← list atom (← decl "badIterators" (← take [.rp,.semi] t))
  let t ← loop "iterator" "badIterators" (← take [.semi] t)
  let arg : List KeyedTable.Read.Atom := if keyed then [.lc,.word "a",.colon,.word "iterator",.rc]
    else [.lb,.word "iterator",.rb]
  let t ← caught keyed arg t
  return ((keyed,bad),← initLog (← take [.rc] t))

def proxyHead := take [.word "new",.word "Proxy",.lp]
def allow := take [.comma,.word "allowProxyTraps",.lp,.lc]
def finish (t : Tokens) := do take [.rp,.rp,.semi] (← endObj t)

def args (fn : String) := take [.word fn,.lp,.word "target",.comma,.word "propertyKey",
  .comma,.word "receiver",.rp]

def reflect (method : String) (t : Tokens) := do
  take [.word "Reflect",.dot,.word method,.lp,.word "target"] (← answer t)

def keys (t : Tokens) := take [.word "ownKeys",.lp,.word "target",.rp,.lc] t

def keysEnd (t : Tokens) := do take [.rp,.semi,.rc] (← reflect "ownKeys" t)

def getEnd (t : Tokens) := do
  take [.comma,.word "propertyKey",.comma,.word "receiver",.rp,.semi,.rc] (← reflect "get" t)

def descriptors (t : Tokens) : Option Tokens := do
  let t ← keysEnd (← template "`${name}::[[OwnPropertyKeys]]}`" (← keys t))
  let t ← take [.comma,.word "getOwnPropertyDescriptor",.lp,.word "target",.comma,
    .word "propertyKey",.rp,.lc] t
  let t ← template "`${name}::[[GetOwnProperty]](${String(propertyKey)})`" t
  take [.comma,.word "propertyKey",.rp,.semi,.rc,.comma] (← reflect "getOwnPropertyDescriptor" t)

def factory (keyed logged : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "makeProxyWithGetHandler",.lp] t
  let t ← if logged then take [.word "log",.comma] t else some t
  let t ← proxyHead (← answer (← take [.word "name",.comma,.word "obj",.rp,.lc] t))
  let t ← allow (← take [.word "obj"] t)
  let t ← if keyed then descriptors t else some t
  let t ← take [.lc] (← args "get" t)
  let msg := if keyed then "`${name}::[[Get]](${String(propertyKey)})`"
    else "`${name}::${String(propertyKey)}`"
  take [.rc] (← finish (← getEnd (← template msg t)))

def call (logged : Bool) : Reader Text := fun t => do
  let t ← take [.word "makeProxyWithGetHandler",.lp] t
  let t ← if logged then take [.word "log",.comma] t else some t
  let (s,t) ← text t
  return (s,← take [.comma] t)

def expected : Reader (List Text) := fun t => do
  let (xs,t) ← list text (← take [.word "log",.comma] (← compare t))
  return (xs,← endCheck t)

end Read
end JsProof.Test262.IteratorZipProxy
