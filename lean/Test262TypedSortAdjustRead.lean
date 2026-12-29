import Test262TypedSortAdjustSyntax

/-!
Read two complete constructor loops, preserving their different view
shapes. The writer parameter must be the full view in both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
def readRow (tracking : Bool) : Reader Row := fun t => do
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take IteratorResize.Read.loop t)
  let (4,t) ← width t | none
  let (8,t) ← width (← take [.comma] t) | none
  let (count,t) ← width (← take [.rp,.semi,.word "const",.word "resizeTo",.eq] t)
  let name := if tracking then "lengthTracking" else "fixedLength"
  let t ← take [.semi,.word "const",.word name,.eq,.word "new",.word "ctor",.lp,
    .word "rab",.comma,.decimal 0] t
  let t ← if tracking then some t else take [.comma,.decimal 4] t
  let t ← take [.rp,.semi,.word "const",.word "taFull",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.comma,.decimal 0,.rp,.semi] t
  let t ← take [.word "WriteUnsortedData",.lp,.word "taFull",.rp,.semi] t
  let t ← take [.word name,.dot,.word "sort",.lp,.word "ResizeAndCompare",.lp,.word "rab",
    .comma,.word "resizeTo",.rp,.rp,.semi] t
  let (test,t) ← Read.check t
  return (⟨count,test⟩,← take [.rc] t)

def parse (t : Tokens) : Option Program := do
  let (x,t) ← readRow false (← Read.writer (← Read.compareFn t))
  let (y,[]) ← readRow true t | none
  return ⟨x,y⟩
end JsProof.Test262.TypedSortAdjust
