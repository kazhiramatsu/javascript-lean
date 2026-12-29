import Test262IteratorZipRowsSyntax
import Test262IteratorZipScript

/-!
Restricted whole-script readers. Bindings for symbol keys, iterables,
the prototype and the getter transcript must precede their use. Reject
unknown computed expressions and accessor return line breaks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


abbrev Tokens := IteratorZip.Tokens
abbrev lexAll := IteratorZip.lexAll


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod)
open KeyedTable.Read (Reader take label word text Atom)
open IteratorStream.Read (list commaList)

def literal : Reader V := fun t => do
  if let some (s,rest) := text t then return (.primitive (.text s),rest)
  let (n,t) ← natural t
  return (num n,t)

def name : Reader Key := fun t => do
  let (s,t) ← word t
  guard (["a","b","c","d","e","f"].contains s)
  return (key s,t)

def symbolKey : Key := .symbol 3

def memberName (sym : Bool) : Reader Key := fun t => do
  if sym then
    if let some u := take [.lb,.word "symbolA",.rb] t then return (symbolKey,u)
  name t

def source : Reader Source := fun t => do
  if let some u := take [.word "undefined"] t then return (.omitted,u)
  if let some u := take [.word "Object",.lp] t then
    let (s,u) ← text u
    return (.boxed s,← take [.rp] u)
  let (xs,t) ← list literal t
  return (.array xs,t)

def change : Reader Edit := fun t => do
  if let some u := take [.word "delete",.word "iterables",.dot] t then
    let (k,u) ← name u
    return (.delete k,← take [.semi] u)
  if let some u := take [.word "iterables",.dot] t then
    let (k,u) ← name u
    return (.addNull k,← take [.eq,.word "null",.semi] u)
  if let some u := take [.word "Object",.dot,.word "defineProperty",.lp,
      .word "iterables",.comma] t then
    let (s,u) ← text u
    guard (["a","b","c","d","e","f"].any fun a => decide (ascii a = s))
    let (visible,u) ← bool (← take [.comma,.lc,.word "enumerable",.colon] u)
    return (.enumerable (.string s) visible,← take [.rp,.semi] (← endObj u))
  return (.none,t)

def getter (logged : Bool) : Reader Source := fun t => do
  let t ← take [.lp,.rp,.lc] t
  if let some u := take [.word "throw"] t then
    let (_,u) ← text (← take [.word "new",.word "Test262Error",.lp] (← nonLine u))
    return (.getter ⟨none,.none,none⟩,← take [.rp,.semi,.rc] u)
  let (tag,t) ← (do
    if let some u := push t then
      guard logged
      let (s,u) ← text u
      return (some s,← closePush u)
    return (none,t))
  let (mutation,t) ← change t
  let (xs,t) ← list literal (← nonLine (← take [.word "return"] t))
  return (.getter ⟨tag,mutation,some xs⟩,← take [.semi,.rc] t)

def property (logged sym bound : Bool) : Reader Column := fun t => do
  if let some u := take [.word "get"] t then
    guard bound
    let (k,u) ← name u
    let (src,u) ← getter logged u
    return (⟨k,src,true,true,true⟩,u)
  let (k,t) ← memberName sym t
  let (src,t) ← source (← take [.colon] t)
  return (⟨k,src,true,true,true⟩,t)

def modification (name : String) : Reader (Option Bool) := fun t => do
  if let some u := take [.word name,.colon] t then
    let (v,u) ← bool u
    return (some v,← take [.comma] u)
  return (none,t)

def entry (logged : Bool) : Reader Column := fun t => do
  let (k,t) ← name t
  let t ← take [.colon,.lc] t
  let (w,t) ← modification "writable" t
  let (e,t) ← modification "enumerable" t
  let (c,t) ← modification "configurable" t
  let (v,t) ← (do
    if let some u := take [.word "get"] t then
      guard w.isNone
      getter logged u
    else source (← take [.word "value",.colon] t))
  return (⟨k,v,w.getD false,e.getD false,c.getD false⟩,← endObj t)

def inherited : Reader Parent := fun t => do
  let t ← take [.lc,.word "get"] (← decl "parent" t)
  let (k,t) ← name t
  let (.getter ⟨none,.none,none⟩,t) ← getter false t | none
  let t ← endObj t
  if let some u := take [.semi] t then return (.raises k,u)
  let ⟨.word "var",_,true⟩::_ := t | none
  return (.raises k,t)

structure Scope where
  logged : Bool := false
  sym : Bool := false
  proto : Option Parent := none

def scope : Reader Scope := fun t => do
  if let some u := initLog t then return ({logged := true},u)
  if let some u := decl "symbolA" t then
    let (_,u) ← text (← take [.word "Symbol",.lp] u)
    return ({sym := true},← take [.rp,.semi] u)
  if let some (p,u) := inherited t then return ({proto := some p},u)
  return ({},t)

def input (sc : Scope) (keyed bound : Bool) : Reader Input := fun t => do
  if let some (sources,u) := list source t then return (.positional sources keyed,u)
  guard keyed
  if let some u := take [.word "Object",.dot,.word "create",.lp,.word "null",.comma,.lc] t then
    guard bound
    let (cols,u) ← commaList (entry sc.logged) .rc 10 u
    return (.named .absent cols,← take [.rp] u)
  let t ← take [.lc] t
  let (parent,t) ← (do
    if let some u := take [.word "__proto__",.colon,.word "parent",.comma] t then
      return (← sc.proto,u)
    return (.root,t))
  let (cols,t) ← commaList (property sc.logged sc.sym bound) .rc 10 t
  return (.named parent cols,t)

def invocation (sc : Scope) (bound : Option Input) : Reader Input := fun t => do
  let (keyed,t) ← staticMethod t
  let (src,t) ← (do
    if let some src := bound then
      guard (src.keyed = keyed)
      return (src,← take [.word "iterables"] t)
    input sc keyed false t)
  return (src,← take [.rp] t)

end Read
end JsProof.Test262.IteratorZipRows
