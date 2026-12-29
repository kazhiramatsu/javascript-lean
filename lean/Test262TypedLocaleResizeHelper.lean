import Test262TypedLocaleResizeSyntax

/-!
The listToString helper reads its separator from two empty strings
and appends plain digits or the empty string. A missing locale slot
must correspond to a literal empty string in the expected list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)

namespace Read

def called := ([.dot,.word "toLocaleString",.lp,.rp] : List KeyedTable.Read.Atom)

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "listToString",.lp,.word "list",.rp,.lc,
    .word "const",.word "comma",.eq,.lb,.str [],.comma,.str [],.rb] t
  let t ← take [.semi,.word "const",.word "len",.eq,.word "list",.dot,.word "length",
    .semi,.word "let",.word "result",.eq,.str [],.semi] (← take called t)
  let t ← take [.word "if",.lp,.word "len",.word ">",.decimal 1,.rp,.lc,
    .word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,.word "i",.word "<",
    .word "len",.minus,.decimal 1,.semi,.word "i"] t
  let ⟨.word "++",_,false⟩::t := t | none
  let t ← take [.rp,.lc,.word "result",.word "+=",.word "list",.lb,.word "i",
    .rb,.plus,.word "comma",.semi,.rc,.rc] t
  let t ← take [.word "if",.lp,.word "len",.word ">",.decimal 0,.rp,.lc,
    .word "result",.word "+=",.word "list",.lb,.word "len",.minus,
    .decimal 1,.rb,.semi,.rc,.word "return"] t
  let ⟨.word "result",_,false⟩::t := t | none
  take [.semi,.rc] t

def cell : Reader Cell := fun t => do
  if let some t := take [.str []] t then return (none,t)
  let (n,t) ← nat t
  return (some n,t)

def list : Nat → Reader Expected
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (c,t) ← cell t
    if let some t := take [.rb] t then return ([c],t)
    let (xs,t) ← list n (← take [.comma] t)
    return (c::xs,t)

def check : Reader Command := fun t => do
  let t ← take [.word "assert",.dot] t
  if let some t := take [.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t then
    let ⟨.word "=>",_,false⟩::t := t | none
    let (x,t) ← name (← take [.lc] t)
    return (.invoke x none,← take [.semi,.rc,.rp,.semi] (← take called t))
  let (x,t) ← name (← take [.word "sameValue",.lp] t)
  let t ← take [.comma,.word "listToString",.lp,.lb] (← take called t)
  let (xs,t) ← list 9 t
  return (.invoke x (some xs),← take [.rp,.rp,.semi] t)

end Read
end JsProof.Test262.TypedLocaleResize
