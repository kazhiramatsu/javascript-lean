import Test262StringPatternFields
import Test262StringPatternMatchRun

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPatternMatch
open TypedArrayBrands (Tokens Reader)
open StringPatternFields (items statements)
open StringPattern.Parser (safe restricted)
open Values (Datum)

abbrev lexAll := RegExpScan.lexAll

def array : Reader (Option String × Option (List Datum))
  | .word "var"::.word a::.gt::.lb::t => do
    guard (safe a)
    let (xs,.semi::t) ← items 64 t | none
    return ((some a,some xs),t)
  | t => some ((none,none),t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let ((name,values),.word "var"::.word id::.gt::.text s::.semi::t) ←
    array (ts.map Lex.Token.kind) | none
  guard (safe id && name != some id && !t.isEmpty)
  let ops ← statements ⟨id,name,none⟩ 20 t
  return ⟨values,s,ops⟩

end JsProof.Test262.StringPatternMatch
