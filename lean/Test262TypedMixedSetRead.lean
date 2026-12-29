import Test262TypedMixedSetSyntax

/-!
Each object literal contains rows separated by commas. A missing
comma between two entries is rejected even across replay chunks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word number Reader)
open TypedCallback.Read (finish)

namespace Read

def one : Reader Piece := fun t => do
  if let some t := take [.word "var",.word "expectedLittleEndian",.eq,.lc] t then
    return (.start true,t)
  if let some t := take [.word "var",.word "expectedBigEndian",.eq,.lc] t then
    return (.start false,t)
  if let some t := take [.rc,.semi] t then return (.stop,t)
  if let some t := probe t then return (.probe,t)
  if let some t := choose t then return (.choose,t)
  if let some (p,t) := entry t then return (p,t)
  let (a,t) ← callback t
  return (.body a,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← one t
    return a :: (← parts n t)

def table : List Piece → Option (List Entry × List Piece)
  | .stop :: tail => some ([],tail)
  | .entry item false :: .stop :: tail => some ([item],tail)
  | .entry item true :: pieces => do
    let (rest,tail) ← table pieces
    return (item::rest,tail)
  | _ => none

end Read

def grouped (pieces : List Piece) : Option Program := do
  let .start true :: ps := pieces | none
  let (little,.start false :: ps) ← Read.table ps | none
  let (big,[.probe,.choose,.body p]) ← Read.table ps | none
  return ⟨⟨little,big⟩,p⟩

def parse (t : Tokens) : Option Program := do grouped (← Read.parts 64 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p

def lookup (name : String) : List Entry → Option Column
  | [] => none
  | first::rest => if first.name = name then some first.expected else lookup name rest

def Tables.observe (tables : Tables) (e : Element) (le : Bool) :=
  lookup e.name (if le then tables.little else tables.big)

def unique : List Entry → Bool
  | [] => true
  | first::rest => (lookup first.name rest).isNone && unique rest
end JsProof.Test262.TypedMixedSet
