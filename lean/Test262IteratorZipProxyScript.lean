import Test262IteratorZipProxyRead

/-!
Check the holder and receiver declarations, trap arguments, closure
bodies and each independently supplied log. An option loop resets the
same array and replaces the option object before every call.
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

namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod checkThis)
open KeyedTable.Read (Reader take label word text Atom datum)
open IteratorStream.Read (list commaList)
open IteratorZipGate.Read (caught loop)

def io (keyed : Bool) (k : String) : Reader Text := fun t => do
  let t ← if keyed then take [.word k,.colon] t else some t
  call false t

def children (keyed : Bool) : Reader (Text × Text × Text) := fun t => do
  let (a,t) ← io keyed "a" t
  let t ← take [.word "throwingIterator",.rp,.comma] t
  let (b,t) ← io keyed "b" t
  let t ← take [.word "iterableReturningThrowingIterator",.rp,.comma] t
  let (c,t) ← io keyed "c" t
  let t ← if keyed then take [.lc,.rc] t else nullObject t
  let t ← take [.rp] t
  return ((a,b,c),(take [.comma] t).getD t)

def elementIterator (t : Tokens) := do
  take [.word "elements",.dot,.word "values",.lp,.rp,.semi] (← decl "elementsIter" t)

def returnsSelf (self : String) (t : Tokens) := do
  take [.word "this",.semi,.rc,.comma] (← answer (← checkThis self t))

def next (self : String) : Reader Text := fun t => do
  let (msg,t) ← event (← body "next" t)
  let t ← answer (← checkThis self t)
  return (msg,← take [.word "elementsIter",.dot,.word "next",.lp,.rp,.semi,.rc,.comma] t)

def records : Reader (Labels × Text) := fun t => do
  let (outer,t) ← call false (← decl "iterables" t)
  let ((a,b,c),t) ← children true (← take [.lc] t)
  return ((⟨outer,a,b,c⟩,[]),← take [.rc,.rp,.semi] t)

def stream : Reader (Labels × Text) := fun t => do
  let ((a,b,c),t) ← children false (← take [.lb] (← decl "elements" t))
  let t ← elementIterator (← take [.rb,.semi] t)
  let (outer,t) ← call false (← decl "iterables" t)
  let t ← returnsSelf "iterables" (← symbolMethod (← take [.lc] t))
  let (msg,t) ← next "iterables" t
  let t ← endObj (← bomb "return" t)
  return ((⟨outer,a,b,c⟩,msg),← take [.rp,.semi] t)

def inputs (t : Tokens) : Option Program := do
  let ((keyed,bad),t) ← before t
  let t ← factory keyed false t
  let ((names,msg),t) ← (if keyed then records else stream) t
  let (method,t) ← staticMethod t
  guard (method = keyed)
  let (events,[]) ← expected (← take [.word "iterables",.rp,.semi] t) | none
  return .inputs keyed bad names msg events

def optionSite (inLoop : Bool) : Reader Trial := fun t => do
  let t ← if inLoop then take [.word "options",.eq] t else decl "options" t
  let (modeTag,t) ← event (← body "mode" (← take [.lc,.word "get"] t))
  let (mode,t) ← if inLoop then do
    some (Objects.Value.undef,← take [.word "mode"] (← answer t))
  else atom (← answer t)
  let t ← take [.semi,.rc,.comma,.word "get"] t
  let (paddingTag,t) ← event (← body "padding" t)
  let t ← take [.lb,.rb,.semi,.rc] (← answer t)
  let (true,t) ← staticMethod (← take [.semi] (← endObj t)) | none
  let (events,t) ← expected (← take [.word "iterables",.comma,.word "options",.rp,.semi] t)
  return (⟨mode,modeTag,paddingTag,events⟩,t)

def options (t : Tokens) : Option Program := do
  let t ← proxyHead (← decl "iterables" (← initLog t))
  let (msg,t) ← event (← keys (← allow (← take [.lc,.rc] t)))
  let (first,t) ← optionSite false (← finish (← keysEnd t))
  let (modes,t) ← list atom (← take [.word "for",.lp,.word "var",.word "mode",.word "of"] t)
  let t ← take [.rp,.lc,.word "log",.dot,.word "length",.eq,.decimal 0,.semi] t
  let (iteration,t) ← optionSite true t
  let [] ← take [.rc] t | none
  return .options msg (first :: modes.map fun mode => {iteration with mode := mode})

end Read

def parse (t : Tokens) : Option Program := Read.inputs t <|> Read.options t
end JsProof.Test262.IteratorZipProxy
