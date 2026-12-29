import Test262TypedLocaleResizeHook

/-!
The two hook bodies share a destination size and a lexical counter.
Fixed and length-tracking views run in separate loops over the same
constructor roster, followed by restoration of both methods.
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

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← parts n t)

def actions : List Piece → Option (List Command)
  | [.close] => some []
  | .step a :: tail => do return a :: (← actions tail)
  | _ => none

def callback (fixed : Bool) (ps : List Piece) : Option (Hook × List Piece) := do
  let .beginLoop f :: .install false a :: .install true b :: rest := ps | none
  let .step (.invoke x (some xs)) :: .close :: tail := rest | none
  guard (f = fixed ∧ a = b ∧ x = if fixed then Name.fixed else Name.tracking)
  return (⟨a,xs⟩,tail)

end Read

def grouped : List Piece → Option Script
  | .setup s :: .helper :: tail => do return .ordinary s (← Read.actions tail)
  | .save :: .helper :: tail => do
    let (left,tail) ← Read.callback true tail
    let (right,[.restore]) ← Read.callback false tail | none
    return .overridden left right
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 64 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedLocaleResize
