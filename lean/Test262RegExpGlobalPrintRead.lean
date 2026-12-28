import Test262RegExpGlobalPrintTerms

/-! Both phases require at least one assertion. Each source call
resolves the replacement method anew, and no arbitrary expression
is allowed in an assertion message. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGlobalPrint
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)

def first (rx : String) : Reader Probe
  | .word obj :: .dot :: .word "lastIndex" :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (obj = rx)
    let (value,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts) ← assign rx xs | none
    let ((s,repl),.comma :: rest) ← call rx ts | none
    let (d,tail) ← literal rest
    return (⟨value,s,repl,d⟩,← BigIntMethod.Parser.close none tail)
  | _ => none

def second (rx count : String) : Reader Probe
  | .word name :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (name = count)
    let (value,ts) ← assign rx xs
    let ((s,repl),.semi :: rest) ← call rx ts | none
    let (d,tail) ← RegExpGlobal.Parser.expected count rest
    return (⟨value,s,repl,d⟩,tail)
  | _ => none

def many (one : Reader Probe) : Nat → Reader (List Probe)
  | 0,_ => none
  | fuel+1,ts => do
    match one ts with
    | none => return ([],ts)
    | some (x,xs) =>
      let (ys,tail) ← many one fuel xs
      return (x :: ys,tail)

def someProbes (one : Reader Probe) (ts : Tokens) : Option (List Probe × Tokens) := do
  let (x,xs) ← one ts
  let (ys,tail) ← many one (xs.length+1) xs
  return (x :: ys,tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,pat),xs) ← Parser.initial (ts.map Lex.Token.kind)
  let (a,tail) ← Parser.someProbes (Parser.first name) xs
  let ((next,body),rest) ← Parser.next name tail
  let (b,[]) ← Parser.someProbes (Parser.second name body.counter) rest | none
  return ⟨pat,a,next,body,b⟩

end JsProof.Test262.RegExpGlobalPrint
