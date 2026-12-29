import Test262TypedSetOffsetSyntax

/-!
Split only after complete semicolon-terminated productions.
Every row checks the same receiver that was just initialized, and
the retained-result form additionally requires the undefined return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)

namespace Read

def compared : Reader Column := fun t => do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word "sample",.comma] t
  let (expected,t) ← array t
  let (_,t) ← text (← take [.rp,.comma] t)
  return (expected,t)

def row : Reader Piece := fun t => do
  let (init,t) ← create (← take [.word "sample",.eq] t)
  let (uses,t) := match take [.word "result",.eq] t with
    | some t => (true,t)
    | none => (false,t)
  let (src,t) ← operand (← take [.word "sample",.dot,.word "set",.lp] t)
  let (arg,t) ← argument (← take [.comma] t)
  let (expected,t) ← compared (← take [.rp,.semi] t)
  let out := Piece.step ⟨init,src,arg,expected,uses⟩
  if !uses then return (out,← take [.rp,.semi] t)
  let t ← take [.plus,.word "sample",.rp,.semi] t
  let t ← take [.word "result",.comma,.word "undefined"] (← take same t)
  return (out,← finish t)

def endOf : Reader Piece := fun t => do
  let t ← take [.rc,.comma,.word "null",.comma,.word "null",.comma] t
  return (.done,← take [.lb,.str (ascii "immutable"),.rb,.rp,.semi] t)

def one : Reader Piece := fun t => header t <|> source t <|> row t <|> endOf t

def pieces : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (x,t) ← one t
    return x :: (← pieces fuel t)

def rows : List Piece → Option (List Row)
  | [.done] => some []
  | .step row :: rest => do return row :: (← rows rest)
  | _ => none

end Read

def grouped : List Piece → Option Program
  | .head k .inlineArray :: .source xs :: rest => do return ⟨k,.fixed xs,← Read.rows rest⟩
  | .head k supply :: rest => do return ⟨k,supply,← Read.rows rest⟩
  | _ => none

def read (s : String) : Option Piece := do
  let t ← (lexAll s).toOption
  let (p,[]) ← Read.one t | none
  return p

def parse (t : Tokens) : Option Program := (Read.pieces t.length t).bind grouped
end JsProof.Test262.TypedSetOffset
