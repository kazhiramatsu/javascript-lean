import Test262TypedSortResizeRead

/-!
Distinguish borrowed Array.prototype.sort.call from the typed-array
method. All other setup, mutation, ordering and assertion syntax shares
the existing reader. No caught typed-array TypeError is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open TypedSortResize (Command Context Order Piece Script)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

namespace Read

def sort : Reader Command := fun t => do
  let t ← take [.word "Array",.dot,.word "prototype",.dot,.word "sort",.dot,.word "call",.lp] t
  let (x,t) ← IteratorResize.Read.name t
  let cmp := take [.comma,.word "OddBeforeEvenComparison"] t
  let t ← take [.rp,.semi] (cmp.getD t)
  return (.sort x (if cmp.isSome then .oddFirst else .standard) false,t)

def one : Reader Piece := fun t => do
  if let some (item,t) := sort t then return (.step item,t)
  let (p,t) ← TypedSortResize.Read.one t
  match p with
  | .step (.sort ..) => none
  | _ => some (p,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← one t
    return p :: (← parts fuel t)

end Read

def grouped := TypedSortResize.grouped

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 128 t)

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (p,[]) ← Read.one t | none
  return p
end JsProof.Test262.ArraySortResize
