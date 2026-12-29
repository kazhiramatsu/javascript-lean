import Test262TypedRABSpeciesRead

/-!
The cross-width block uses a byte initializer plus an auto Uint16 view.
The tail asserts every destination element separately and in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open IteratorResize.Read (nat width)
open IteratorResizeCallback.Read (items same compare)
open DataViews (Bytes)

namespace Read

def readAt (i : Nat) : Reader Datum := fun t => do
  let t ← take [.word "a",.lb,.decimal i,.rb,.comma] (← same t)
  let (x,t) ← KeyedTable.Read.datum t
  return (x,← take [.rp,.semi] t)

def half : Reader Piece := fun t => do
  let t ← take [.lc,.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t
  let (value,t) ← writes "Uint8Array" 8 (← take [.decimal 8,.comma,.decimal 16,.rp,.semi] t)
  guard (value = 255)
  let (k,t) ← cls "Uint16Array" nat t
  let (start,t) ← values "lengthTracking" (← tracking t)
  let t ← resized nat k (← take [.rp,.semi] (← invoke (← enable t)))
  let (n,t) ← length t
  guard (n = 4)
  let (a,t) ← readAt 0 t
  let (b,t) ← readAt 1 t
  let (c,t) ← readAt 2 t
  let (d,t) ← readAt 3 t
  return (.half ⟨k,start,[a,b,c,d]⟩,← take [.rc] t)

def one : Reader Piece := fun t => loop t <|> half t

def pieces : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p::(← pieces n t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p

def grouped : List Piece → Option Program
  | [] => none
  | xs => some ⟨xs⟩

def parse (t : Tokens) : Option Program := (Read.pieces t.length t).bind grouped
end JsProof.Test262.TypedRABSpecies
