import Test262ArraySortDeleteProxyRead

/-!
An in-place comparison may install an own, non-configurable element.
Keep every assertion value as data checked separately by the semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader datum)
open Assignments (ascii)
namespace Read
local infixr:65 " +++ " => List.append

def make (t : Tokens) : Option Piece := do
  let [] ← take (bind "arr" +++ arrayCtor 3 +++ [.semi] +++ writes "arr") t | none
  return .make

def locking (t : Tokens) : Option Piece := do
  let t ← take (raising +++ call "arr" "sort" +++ comparing) t
  let t ← take (define "arr" "2" +++ [.word "value",.colon,.minus,.decimal 1,.comma,
    .word "configurable",.colon,.word "false",.comma,.word "writable",.colon,.word "true",
    .rc,.rp,.semi]) t
  let (_,t) ← text (← compareEnd t)
  let [] ← take close t | none
  return .locking

def afterView (t : Tokens) : Option Piece := do
  let (xs,t) ← compare "ta" t
  let [] ← take [.comma,.word "label",.rp,.semi,.rc,.rc,.rc] t | none
  return .afterView xs

def afterOrdinary (t : Tokens) : Option Piece := do
  let (xs,t) ← compare "arr" t
  let [] ← label t | none
  return .afterOrdinary xs

def read : Tokens → Option Piece
  | t@(⟨.word "if",_,_⟩::_::⟨.word "testable",_,_⟩::_) => loop t
  | t@(⟨.word "if",_,_⟩::_::_::⟨.word "Proxy",_,_⟩::_) => freeze t
  | t@(⟨.word "if",_,_⟩::_) => probe t
  | t@(⟨.word "Object",_,_⟩::_) => length t
  | t@(⟨.word "Array",_,_⟩::_) => spy t
  | t@(⟨.word "var",_,_⟩::⟨.word "spy",_,_⟩::_) => handler t
  | t@(⟨.word "var",_,_⟩::_) => make t
  | t@(⟨.word "assert",_,_⟩::_::⟨.word "throws",_,_⟩::_) => resizing t <|> locking t
  | t@(⟨.word "assert",_,_⟩::_) => afterView t <|> afterOrdinary t
  | _ => none

end Read

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  Read.read t

def grouped : List Piece → Option Program
  | [.probe n,.loop,.length,.resizing,.afterView v,.freeze,.handler,.spy a b c k x,
     .make,.locking,.afterOrdinary u] => some ⟨n,v,a,b,c,k,x,u⟩
  | _ => none
end JsProof.Test262.ArraySortDelete
