import Test262StringSearchState

/-! The ordinary reader handles all simple calls. The extra length
form is admitted only as the second argument of a direct call, with
a literal or an earlier binding in each preceding position. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSearch
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)

def input (env : Scope) : Reader StringScripts.Argument
  | .text t :: xs => some (text t,xs)
  | .word name :: xs => do
    guard (env.values.contains name)
    return (.name name,xs)
  | _ => none

def offset : Reader Int
  | .rp :: xs => some (0,xs)
  | .sign negative :: .decimal n :: .rp :: xs => do
    guard (n ≤ 2^53)
    return (if negative then -Int.ofNat n else Int.ofNat n,xs)
  | _ => none

def lengthCall (env : Scope) (same : Bool) : Reader Term := fun ts => do
  let (r,.dot :: .word method :: .lp :: xs) ← input env ts | none
  let _ ← library.method method
  guard (method ≠ "lastIndexOf")
  let (q,.comma :: .word name :: .dot :: .word "length" :: rest) ← input env xs | none
  guard (env.values.contains name)
  let (d,tail) ← offset rest
  if same then
    let .comma :: more := tail | none
    let (v,last) ← literal more
    return (.length ⟨method,r,q,name,d,v⟩,← close none last)
  return (.length ⟨method,r,q,name,d,.flag true⟩,← close none tail)

def extension (env : Scope) : Reader Term
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => lengthCall env true xs
  | .word "assert" :: .lp :: xs => lengthCall env false xs
  | _ => none

def statement (env : Scope) : Reader (Scope × Term) := fun ts => do
  if let some ((next,stmt),tail) := StringScripts.Parser.statement library env ts then
    guard (permits stmt)
    return ((next,.plain stmt),tail)
  let (term,rest) ← extension env ts
  return ((env,term),rest)

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  Parser.statements ts.length {} (StringScripts.Parser.kinds false ts)

end JsProof.Test262.StringSearch
