import Test262IntlExponentLex
import ObjectIntlCompactProfile
import ObjectIntlCompactInput

/-!
Two execution schedules. Direct formatting constructs each width once.
The parts script constructs each pair inside the loop. Missing final
elements in the expectation rows use the earlier short binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompact
open Values Objects


open Intl.Compact
open Intl.Sign (Site locale)
open IntlExponent (Answer readAnswer)
open IntlSign.Read (Words template literal)
open PromiseMethod (take Reader)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlExponent.lexAll

structure Program where
  parts : Bool
  locale : Site
  expected : List Answer
  deriving Repr, Lean.ToExpr

namespace Read

def words : Input → Words
  | .nan => [.word "NaN"]
  | .infinity b => IntlSign.Read.signed b [.word "Infinity"]
  | .finite .n9 => [.number 987654321]
  | .finite .n8 => [.number 98765432]
  | .finite .n5 => [.number 98765]
  | .finite .n4 => [.number 9876]
  | .finite .n3 => [.number 159]
  | .finite n => [IntlExponent.Read.decimal n.text]

def binding : Width → String
  | .short => "nfShort"
  | .long => "nfLong"

def create (w : Width) (ts : Tokens) : Option (Site × Tokens) := do
  let head ← take [.word "const",.word (binding w),.eq,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp] ts
  let (tag,t) ← IntlSign.Read.text head
  let loc ← locale tag
  let rest ← take [.comma,.lc,.word "notation",.colon,literal "compact",.comma,
    .word "compactDisplay",.colon,literal w.name,.comma,.rc,.rp,.semi] t
  return (loc,rest)

def format (w : Width) : List Input → Reader (List Answer)
  | [],ts => some ([],ts)
  | x::xs,ts => do
    let head ← take ([.word "assert",.dot,.word "sameValue",.lp,.word (binding w),
      .dot,.word "format",.lp] ++ words x ++ [.rp,.comma]) ts
    let (expected,t) ← readAnswer false head
    let (more,tail) ← format w xs (← take [.rp,.semi] t)
    return (expected::more,tail)

def trailing (short : Answer) (ts : Tokens) : Option (Answer × Tokens) := do
  let t ← take [.comma] ts
  if let ⟨.rb,_⟩::more := t then return (short,more)
  let (v,u) ← readAnswer true t
  return (v,← take [.comma,.rb] u)

def table : List Input → Reader (List Answer)
  | [],ts => some ([],ts)
  | x::xs,ts => do
    let head ← take ([.lb] ++ words x ++ [.comma]) ts
    let (short,t) ← readAnswer true head
    let (long,u) ← trailing short t
    let (more,tail) ← table xs (← take [.comma] u)
    return (short::long::more,tail)

end Read

end JsProof.Test262.IntlCompact
