import Test262StringIterationRead
import Test262RegExpMatchOrderTerms

/-! Count and own indexed observations following one completed call.
Index literals are limited to exact array indices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchOrder
abbrev lexAll := PrefixCountScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)
open StringIteration.Parser (assertion)

def entries (log : String) : Nat → Tokens → Option (List (Nat × Values.Datum))
  | _,[] => some []
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
      .lb :: .decimal i :: .rb :: .comma :: xs => do
    guard (log = name ∧ i < Objects.Arrays.maxLength)
    let (d,xs) ← literal xs
    return (i,d) :: (← entries log k (← close none xs))
  | _,_ => none

def observed (n : Names) : Tokens → Option Expected
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (calls,.comma :: .word name :: tail) ← literal xs | none
    guard (name = n.count)
    let (len,xs) ← literal (← assertion n.log "length" (← close none tail))
    let values ← entries n.log xs.length (← close none xs)
    guard (!values.isEmpty)
    return ⟨calls,len,values⟩
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((n,proto),tail) ← globals ts
  let ((getMatch,b),tail) ← matchingBody n tail
  let ((getFlags,convert,flags),tail) ← flagsBody n tail
  let (arg,tail) ← loan n tail
  return ⟨⟨proto,b,flags,arg,getFlags,convert,getMatch⟩,← observed n tail⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpMatchOrder
