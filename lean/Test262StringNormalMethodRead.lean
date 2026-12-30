import Test262StringNormalMethodRun
import Test262RegExpArrowScan

/-! Strict occurrence checks for the function call, the guard,
captured variables, accumulation and the argument to normalize. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)

abbrev lexAll := RegExpArrowScan.lexAll

def fresh (used : List String) (n : String) :=
  RegExpSymbolCall.fresh ("RangeError"::"Test262Error"::used) n

def suffix (name : String) : Tokens → Bool
  | [.rc,.word "if",.lp,.text k,.word "in",.word "String",.dot,.word "prototype",
     .rp,.lc,.word n,.lp,.rp,.semi,.rc] =>
    n == name && k == (bytes "normalize").map Char.toNat
  | _ => false

def generic (name : String) : Reader Block
  | .word "var"::.word obj::.gt::.lc::.word "toString"::.colon::.lp::.rp::.word "=>"::.text s::
    .comma::.word "normalize"::.colon::.word "String"::.dot::.word "prototype"::.dot::
    .word "normalize"::.rc::.semi::.word "assert"::.dot::.word "sameValue"::.lp::
    .word n::.dot::.word "normalize"::.lp::.rp::.comma::.text v::.rp::.semi::ts => do
    guard (fresh [name] obj && n == obj)
    return (.borrowed obj s v,ts)
  | _ => none

def errorCase : Reader Block
  | .word "assert"::.dot::.word "throws"::.lp::.word "RangeError"::.comma::
    .lp::.rp::.word "=>"::.text s::.dot::.word "normalize"::.lp::.text form::.rp::
    .comma::.text _::.rp::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.text a::.dot::.word "normalize"::
    .lp::.rp::.comma::.text v::.rp::.semi::ts => some (.rejected s form a v,ts)
  | _ => none

def loop (name : String) : Reader Block
  | .word "var"::.word a::.gt::.text []::.semi::.word "var"::.word b::.gt::.text []::.semi::
    .word "for"::.lp::.word "var"::.word i::.gt::.decimal 0::.semi::
    .word j::.logical .coalesce::.decimal count::.semi::.word z::.question::.rp::.lc::
    .word x::.word "+="::.text u::.semi::.word y::.word "+="::.text v::.semi::.rc::
    .word "assert"::.dot::.word "sameValue"::.lp::.word left::.dot::.word "normalize"::
    .lp::.text form::.rp::.comma::.word right::.rp::.semi::ts => do
    guard (fresh [name] a && fresh [name,a] b && fresh [name,a,b] i)
    guard (j = i ∧ z = i ∧ x = a ∧ y = b ∧ left = a ∧ right = b)
    guard (count ≤ 128 ∧ count * u.length ≤ 256 ∧ count * v.length ≤ 256)
    return (.counted ⟨u,v,count,form⟩,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "function"::.word n::.lp::.rp::.lc::xs := ts.map Lex.Token.kind | none
  guard (fresh [] n)
  let (block,tail) ← generic n xs <|> errorCase xs <|> loop n xs
  guard (suffix n tail)
  return ⟨n,block⟩

end JsProof.Test262.StringNormalMethod
