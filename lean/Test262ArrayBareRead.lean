import Test262ArrayBareSyntax

/-!
The Script prelude and each complete declaration plus assertion
are parsed separately. Only the named binding just assigned can be
called. No property receiver is inferred from the preceding load.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open Objects.ArrayBare (Site Method)
open Assignments (ascii)

namespace Read

def use (ts : Tokens) : Option Piece := do
  let (x,t) ← word (← take [.word "var"] ts)
  let (id,m) ← resolve x
  let t ← take [.eq,.word "Array",.dot,.word "prototype"] t
  let t ← if x = "iterator" then take [.lb,.word "Symbol",.dot,.word "iterator",.rb] t
           else take [.dot,.word x] t
  let t ← take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word x,.lp] t
  let (vs,t) ← args 2 t
  if x = "sort" then guard (decide (vs = [.object 1]))
  let t ← take [.semi,.rc,.comma] t
  let (_,t) ← text t
  let [] ← take [.rp,.semi] t | none
  return .use ⟨key x,id,m,vs⟩

def read : Tokens → Option Piece
  | t@(⟨.lb,_,_⟩::_) => guarded t
  | t@(⟨.word "function",_,_⟩::_) => callback t
  | t@(⟨.word "var",_,_⟩::⟨.word "index",_,_⟩::_) => argument "index" "valueOf" .index t
  | t@(⟨.word "var",_,_⟩::⟨.word "separator",_,_⟩::_) => argument "separator" "toString" .separator t
  | t => use t

def collect : List Piece → Option (List Site)
  | [] => some []
  | (.use s)::rest => (collect rest).map (List.cons s)
  | _ => none

end Read

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  Read.read t

def grouped : List Piece → Option Program
  | .globalGuard :: .callback :: .index :: .separator :: (.use s) :: rest =>
    (Read.collect rest).map fun tail => ⟨s::tail⟩
  | _ => none
end JsProof.Test262.ArrayBare
