import Test262TypedRABSpanRead
import Test262IteratorResizeSliceSyntax

/-!
Retain every assertion in a loop, including repeated method calls with
the original evil object. Each call can have its own argument position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take Reader)
open IteratorResize.Read (width)
open IteratorResizeCallback.Read (same)
open IteratorSearch (Edit)
open TypedRABSpan (Side)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Query where
  args : Side
  want : Option (List Datum)
  deriving Lean.ToExpr

structure Piece where
  size : Nat
  fixed : Bool
  writes : Nat
  edit : Edit
  checks : List Query
  finalSize : Nat
  deriving Lean.ToExpr

structure Program where
  cases : List Piece
  deriving Lean.ToExpr

namespace Read

def tests (label : String) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | n+1,t => do
    if let some ((args,want),t) := TypedRABSpan.Read.assertion label "slice" "TypeError" t then
      let (qs,t) ← tests label n t
      return (⟨args,want⟩::qs,t)
    return ([],t)

def one : Reader Piece := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let ((x,fixed),t) ← IteratorSearch.Read.array n t
  let (count,t) ← IteratorResizeSlice.Read.loop x t
  let (edit,t) ← IteratorResizeSlice.Read.change t
  let (qs,t) ← tests x.text 8 t
  let (size,t) ← width (← take [.word "rab",.dot,.word "byteLength",.comma] (← same t))
  return (⟨n,fixed,count,edit,qs,size⟩,← take [.rp,.semi,.rc] t)

def loops : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p::(← loops n t)

end Read

def read (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (p,[]) ← Read.one t | none
  return p

def grouped : List Piece → Option Program
  | [] => none
  | xs => some ⟨xs⟩

def parse (ts : Tokens) : Option Program := (Read.loops ts.length ts).bind grouped
end JsProof.Test262.TypedRABSlice
