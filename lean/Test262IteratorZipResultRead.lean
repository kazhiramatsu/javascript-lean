import Test262IteratorZipResultSyntax
import Test262IteratorZipTemplates
import Test262IteratorZipScript

/-!
Recognize each template's complete interpolation and each access to
the captured underlying iterator. A substituted literal or a newline
after return cannot select the factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod arrayConstructor)

abbrev Tokens := IteratorZip.Tokens
abbrev lexAll := IteratorZip.Templates.lexAll


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod checkThis)
open KeyedTable.Read (Reader take label word text Atom)
open IteratorStream.Read (list commaList)

def template (front back : String) (t : Tokens) := do
  take [.word ("`" ++ front ++ "${name}" ++ back ++ "`"),.rp,.semi] (← push t)

def getter (unexpected : Bool) (name : String) (t : Tokens) := do
  let t ← body name (← take [.word "get"] t)
  let t ← template (if unexpected then "unexpected get " else "get ") (".result." ++ name) t
  take [.word "result",.dot,.word name,.semi,.rc] (← nonLine (← take [.word "return"] t))

def method (leave : Bool) (t : Tokens) : Option Tokens := do
  let n := if leave then "return" else "next"
  let t ← body n t
  let t ← checkThis "iterator" (← template "call " (" " ++ n) t)
  let t ← if leave then some t else do
    take [.word "elementsIter",.dot,.word "next",.lp,.rp,.semi] (← decl "result" t)
  let t ← take [.lc] (← nonLine (← take [.word "return"] t))
  let t ← getter leave "value" (← take [.comma] (← getter leave "done" t))
  take [.semi,.rc] (← endObj t)

def factory (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "makeIterator",.lp,.word "log",.comma,.word "name",
    .comma,.word "elements",.rp,.lc] t
  let t ← take [.word "elements",.dot,.word "values",.lp,.rp,.semi] (← decl "elementsIter" t)
  let t ← method false (← take [.lc] (← decl "iterator" t))
  let t ← endObj (← method true (← take [.comma] t))
  take [.word "iterator",.semi,.rc] (← nonLine (← take [.semi,.word "return"] t))

def invocation (keyed : Bool) : Reader Input := fun t => do
  let (k,t) ← if keyed then do
    let (k,t) ← word t
    guard (["first","second","third","fourth"].contains k)
    some (k,← take [.colon] t)
  else some ("",t)
  let (name,t) ← text (← take [.word "makeIterator",.lp,.word "log",.comma] t)
  let (ns,t) ← list natural (← take [.comma] t)
  return (⟨k,name,ns.map num⟩,← take [.rp] t)

def input : Reader (Bool × List Input) := fun t => do
  let t ← decl "iterables" t
  if let some u := take [.lc] t then
    let (xs,u) ← commaList (invocation true) .rc 8 u
    guard ((xs.map Input.label).eraseDups.length == xs.length)
    return ((true,xs),← take [.semi] u)
  let (xs,t) ← list (invocation false) t
  return ((false,xs),← take [.semi] t)

def message : Reader Text := fun t => do
  let (s,t) ← text (← push t)
  return (s,← closePush t)

def branch : Reader (List Text) := fun t => do
  let t ← take [.lc,.word "expected",.dot,.word "push",.lp] t
  let (tail,t) ← commaList text .rp 32 t
  return (tail,← take [.semi,.word "break",.semi,.rc] t)

def option (s : String) := take [.word "case",.str (ascii s),.colon]

def parse (t : Tokens) : Option Program := do
  let (modes,t) ← list text (← decl "modes" t)
  guard (modes = ["shortest","longest","strict"].map ascii)
  let t ← factory (← take [.semi] t)
  let t ← initLog (← take [.word "for",.lp,.word "var",.word "mode",.word "of",.word "modes",
    .rp,.lc] t)
  let ((keyed,xs),t) ← input t
  let (selected,t) ← staticMethod (← decl "it" t)
  guard (selected = keyed)
  let t ← take [.word "iterables",.comma,.lc,.word "mode",.rc,.rp,.semi] t
  let (enter,t) ← message t
  let t ← take [.word "for",.lp,.word "var",.word "v",.word "of",.word "it",.rp,.lc] t
  let (loop,t) ← message t
  let (expected,t) ← commaList text .rb 120 (← take [.lb] (← decl "expected" (← take [.rc] t)))
  let t ← take [.semi,.word "switch",.lp,.word "mode",.rp,.lc] t
  let (short,t) ← branch (← option "shortest" t)
  let (full,t) ← branch (← option "strict" (← option "longest" t))
  let t ← endCheck (← take [.word "log",.comma,.word "expected"] (← compare (← take [.rc] t)))
  let [] ← take [.rc] t | none
  return ⟨keyed,modes,xs,enter,loop,expected,short,full⟩

end Read

abbrev parse := Read.parse
end JsProof.Test262.IteratorZipResult
