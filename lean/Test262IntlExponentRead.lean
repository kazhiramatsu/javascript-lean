import Test262IntlExponentRows

/-!
Each source row must contain its own argument followed by the two
expectations, first engineering then scientific. Verify the two independent
formatter constructions and the complete for-of destructuring body.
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

namespace Read

def binding : Scale → String
  | .triple => "nfEngineering"
  | .single => "nfScientific"

def call (parts : Bool) (s : Scale) : Words :=
  let front : Words := if parts then [.word "verifyFormatParts",.lp]
    else [.word "assert",.dot,.word "sameValue",.lp]
  let last : Words := if parts then [.comma,template ("${number} - " ++ s.name)] else []
  front ++ [.word (binding s),.dot,.word (if parts then "formatToParts" else "format"),
    .lp,.word "number",.rp,.comma,.word s.name] ++ last ++ [.rp,.semi]

def step (parts : Bool) (s : Scale) (ts : Tokens) : Option (Site × Tokens) := do
  let head ← take [.word "const",.word (binding s),.eq,.lp,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp] ts
  let (tag,t) ← IntlSign.Read.text head
  let loc ← locale tag
  let rest ← take ([.comma,.lc,.word "notation",.colon,literal s.name,.rc,.rp,.rp,.semi] ++
    call parts s) t
  return (loc,rest)

end Read

def parse (ts : Tokens) : Option Program := do
  let parts := match ts with | ⟨.word "function",_⟩::_ => true | _ => false
  let t ← start parts ts
  let head ← take [.word "const",.word "tests",.eq,.lb] t
  let (xs,mid) ← Read.rows parts arguments head
  let after ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "number",.comma,
    .word "engineering",.comma,.word "scientific",.rb,.word "of",.word "tests",.rp,.lc] mid
  let (loc,left) ← Read.step parts .triple after
  let (second,right) ← Read.step parts .single left
  guard (loc = second)
  let [] ← take [.rc] right | none
  return ⟨parts,loc,xs⟩

end JsProof.Test262.IntlExponent
