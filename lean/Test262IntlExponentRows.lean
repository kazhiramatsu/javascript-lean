import Test262IntlExponentLex
import ObjectIntlExponentNotation

/-!
Bind all positive and exceptional Number arguments in the source table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


open Intl.Exponent
open Intl.Sign (Site locale)
open IntlSign.Read (Words template literal)
open PromiseMethod (take Reader)

abbrev Table := List (Answer × Answer)

structure Program where
  parts : Bool
  locale : Site
  rows : Table
  deriving Repr, Lean.ToExpr

namespace Read

def words : Input → Words
  | .nan => [.word "NaN"]
  | .infinity b => IntlSign.Read.signed b [.word "Infinity"]
  | .finite .units => [.number 543]
  | .finite .tens => [.number 5430]
  | .finite .thousands => [.number 543000]
  | .finite n => [decimal n.text]

def rows (parts : Bool) : List Input → Reader Table
  | [],ts => some ([],ts)
  | x::xs,ts => do
    let head ← take ([.lb] ++ words x ++ [.comma]) ts
    let (left,a) ← readAnswer parts head
    let (right,b) ← readAnswer parts (← take [.comma] a)
    let (rest,tail) ← rows parts xs (← take [.comma,.rb,.comma] b)
    return ((left,right)::rest,tail)

end Read
end JsProof.Test262.IntlExponent
