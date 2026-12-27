import Test262StringCallbackLogInput

/-! Compare each observed log row with the IIFE receiver, the literal
string argument, a safe position and the displayed boxed subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringCallbackLog
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def display (receiver : String) : Reader String
  | .word "var" :: .word id :: .gt :: .word obj :: .dot :: .word "toString" ::
      .lp :: .rp :: .semi :: xs => do
    guard (obj = receiver)
    return (id,xs)
  | _ => none

def row (calls thisName shown : String) : Reader Row
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word log :: .lb ::
      .decimal i :: .rb :: .comma :: .lb :: .word self :: .comma :: .text search ::
      .comma :: .decimal n :: .comma :: .word input :: .rb :: tail => do
    guard (log = calls ∧ self = thisName ∧ input = shown)
    guard (i < Objects.Arrays.maxLength ∧ n ≤ 9007199254740991)
    return (⟨i,search,n⟩,← close none tail)
  | _ => none

def rows (calls thisName shown : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,ts => do
    let (x,more) ← row calls thisName shown ts
    return x :: (← rows calls thisName shown n more)
  | 0,_ => none

def script (ts : Tokens) : Option Program := do
  let (self,xs) ← thisRef ts
  let (calls,xs) ← empty xs
  let ((body,rest,replacement),xs) ← closure calls xs
  let ((pattern,query),xs) ← boxed xs
  let ((receiver,subject),xs) ← boxed xs
  let ((answer,mode),xs) ← applyMethod receiver pattern body xs
  let (n,xs) ← size calls xs
  let (value,xs) ← result answer xs
  let (shown,xs) ← display receiver xs
  guard (fresh [self,calls,body,rest,pattern,receiver,answer,shown])
  return ⟨⟨mode,subject,query,replacement⟩,n,value,← rows calls self shown xs.length xs⟩

end Parser

def parse (ts : Lex.Tokens) := if Parser.joined ts then Parser.script (ts.map (·.kind)) else none

end JsProof.Test262.StringCallbackLog
