import Test262IntlSignPartsLex
import Test262IntlSignRead

/-!
Check the full helper including the increment, property reads, diagnostic
templates and actual/expected order. Distinguish captured table values from
inline array literals in direct assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSignParts
open Values Objects


open Intl.Sign (Piece Parts)
abbrev Program := IntlSign.Commands Parts

namespace Read
open PromiseMethod (take Reader)
open IntlSign.Read (Words template)

def part : Reader Piece
  | ⟨.word "#part",_⟩::⟨.str k,_⟩::⟨.str v,_⟩::ts => some ((k,v),ts)
  | _ => none

def value (ts : Tokens) : Option (Parts × Tokens) := do
  let t ← take [.lb] ts
  IntlNumeral.Read.rows part 8 t

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def array (x : String) : Words :=
  same ++ [.word "Array",.dot,.word "isArray",.lp,.word x,.rp,.comma,.word "true",.comma,
    template ("${message}: " ++ x ++ " is Array"),.rp,.semi]

def size (x : String) : Words := [.word x,.dot,.word "length"]

def get (name field : String) : Words := [.word name,.lb,.word "i",.rb,.dot,.word field]

def check (field : String) : Words :=
  same ++ get "actual" field ++ [.comma] ++ get "expected" field ++
    [.comma,template ("${message}: parts[${i}]." ++ field),.rp,.semi]

def helper : Words :=
  [.word "function",.word "verifyFormatParts",.lp,.word "actual",.comma,.word "expected",
    .comma,.word "message",.rp,.lc] ++ array "expected" ++ array "actual" ++
  same ++ size "actual" ++ [.comma] ++ size "expected" ++
    [.comma,template "${message}: length",.rp,.semi,.word "for",.lp,.word "let",.word "i",
     .eq,.number 0,.semi,.word "i",.word "#<"] ++ size "actual" ++
    [.semi,.increment,.word "i",.rp,.lc] ++ check "type" ++ check "value" ++ [.rc,.rc]
end Read

def parse (ts : Tokens) : Option Program := do
  let rest ← PromiseMethod.take Read.helper ts
  IntlSign.Read.program true Read.value rest

end JsProof.Test262.IntlSignParts
