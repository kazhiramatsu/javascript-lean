import ReplayBasis
import Test262AccessorCatalogue

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

/-- Store spelling and parsed questions. The kernel computes the token list
from these bytes for both the scanner and the parser certificates. -/
structure CatalogueSpelling where
  text : String
  ticks : Nat
  initial : Bool
  out : Bool
  lf : Bool
  tests : AccessorCatalogue.Program
  deriving Lean.ToExpr

def CatalogueSpelling.tokens (c : CatalogueSpelling) : Runtime.Tokens :=
  let input := JsProof.bytes c.text ++ (if c.lf then ['\n'] else [])
  match FunctionAlias.Chunk.block c.ticks c.initial input with
  | some (tokens,_,_) => tokens
  | none => []

def CatalogueSpelling.part (c : CatalogueSpelling) : AccessorCatalogue.Part :=
  ⟨⟨c.text,c.ticks,c.out,c.tokens,c.lf⟩,c.tests⟩

structure CataloguePieces where
  c0 : CatalogueSpelling
  c1 : CatalogueSpelling
  c2 : CatalogueSpelling
  c3 : CatalogueSpelling
  c4 : CatalogueSpelling
  c5 : CatalogueSpelling
  c6 : CatalogueSpelling
  c7 : CatalogueSpelling
  c8 : CatalogueSpelling
  c9 : CatalogueSpelling
  c10 : CatalogueSpelling
  c11 : CatalogueSpelling
  c12 : CatalogueSpelling
  c13 : CatalogueSpelling
  c14 : CatalogueSpelling
  c15 : CatalogueSpelling
  c16 : CatalogueSpelling
  c17 : CatalogueSpelling
  c18 : CatalogueSpelling
  c19 : CatalogueSpelling
  c20 : CatalogueSpelling
  c21 : CatalogueSpelling
  c22 : CatalogueSpelling
  c23 : CatalogueSpelling
  deriving Lean.ToExpr

elab "accessorCatalogue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chars := JsProof.bytes body
  let mut line := false
  let mut pieces : Array CatalogueSpelling := #[]
  for i in [:24] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (24-i)
    let mut ticks := 0
    let terminal := i == 23
    while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
      let c :: cs := chars | throwError "unexpected catalogue checkpoint"
      let some (q,tail) := FunctionAlias.piece line c cs | throwError "unsupported catalogue lexeme"
      chars := tail
      line := q.after
      ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n'
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := FunctionAlias.Chunk.block ticks initial start
      | throwError "invalid catalogue checkpoint"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid catalogue UTF-8 boundary"
    let some tests := AccessorCatalogue.parse tokens | throwError "invalid catalogue statement"
    pieces := pieces.push ⟨text,ticks,initial,line,boundary,tests⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23] := pieces.toList | throwError "incomplete catalogue partition"
  return Lean.toExpr (CataloguePieces.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23)
