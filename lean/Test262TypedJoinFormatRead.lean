import Test262TypedJoinFormatSyntax

/-!
Bind the two source variants to either one call with no arguments,
or a sequence of assignments to a common separator binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)

namespace Read

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← parts n t)

def rows : List Piece → Option (List Row)
  | [.stop] => some []
  | .row r::tail => do return r::(← rows tail)
  | _ => none

end Read

def grouped : List Piece → Option Program
  | [.array xs,.start,.single,.stop] => some ⟨xs,[⟨.primitive .undef,false⟩]⟩
  | .array xs::.start::.declare::tail => do return ⟨xs,← Read.rows tail⟩
  | _ => none

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p

def parse (t : Tokens) : Option Program := do grouped (← Read.parts 32 t)
end JsProof.Test262.TypedJoinFormat
