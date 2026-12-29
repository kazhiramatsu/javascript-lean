import Test262IteratorZipScript

/-!
Counted factories record the actual length operand per iterator. The
final done assertions and trace are parsed independently of those limits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take datum label word Atom)
open IteratorStream.Read (list commaList)
open Iteration.Helper (Request)

def counterFactory (t : Tokens) := do
  let t ← take [.word "function",.word "makeIter",.lp,.word "name",.comma,.word "length",.rp,.lc] t
  let t ← take [.decimal 0,.semi,.word "return"] (← decl "count" t)
  let t ← body "next" (← take [.lc] (← nonLine t))
  let t ← KeyedScan.postfixInc (← take [.word "count"] t)
  let t ← push (← take [.semi] t)
  let t ← take [.str (GeneratorMeta.ascii "call "),.plus,.word "name",.plus,
    .str (GeneratorMeta.ascii " next"),.rp,.semi,.word "return"] t
  let t ← take [.lc,.word "done",.colon,.word "count",.word ">",.word "length"] (← nonLine t)
  let t ← body "return" (← take [.semi,.rc,.comma] (← endObj t))
  let t ← take [.str (GeneratorMeta.ascii "unexpected call "),.plus,.word "name",.plus,
    .str (GeneratorMeta.ascii " return"),.rp,.semi,.rc] (← push t)
  take [.semi,.rc] (← endObj t)

def counterItem (keyed : Bool) (x : String) : Reader (String × Source) := fun t => do
  let t ← if keyed then take [.word x,.colon] t else some t
  let (name,t) ← string (← take [.word "makeIter",.lp] t)
  let (len,t) ← natural (← take [.comma] t)
  return ((x,.counter name len),← take [.rp] t)

def counterScript (t : Tokens) : Option Program := do
  let t ← counterFactory (← initLog t)
  let (keyed,t) ← staticMethod (← decl "it" t)
  let t ← take [if keyed then .lc else .lb] t
  let (a,t) ← counterItem keyed "a" t
  let (b,t) ← counterItem keyed "b" (← take [.comma] t)
  let (c,t) ← counterItem keyed "c" (← take [.comma] t)
  let t ← take [if keyed then .rc else .rb,.comma,.lc,.word "mode",.colon] ((take [.comma] t).getD t)
  let (mode,t) ← string t
  let (x,t) ← request (← take [.rp,.semi] (← endObj t))
  let (y,t) ← request t
  let (z,t) ← request (← decl "result" (← reset t))
  let (trace,[]) ← assertLog (← isDone false true t) | none
  let input : Input := ⟨keyed,[("a","a"),("b","b"),("c","c")],.text mode⟩
  return ⟨[a,b,c],[.start input,.request x .effect,.request y .effect,.reset,
    .request z (.done false),trace]⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.loggedScript t <|> Read.reentry t <|> Read.counterScript t
end JsProof.Test262.IteratorZip
