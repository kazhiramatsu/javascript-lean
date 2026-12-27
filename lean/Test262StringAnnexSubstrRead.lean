import Test262StringAnnexSubstrRun
import Test262StringLiteralScan

/-! Reuse the ordinary string-method reader. Additionally allow one
counter increment as the sole body of a valueOf closure. A successful
invocation requires the counter to be mutable, initially zero and below
the safe-integer limit. A fall-through call returns undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringAnnexSubstr
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open Objects
open StringScripts (Statement Body)
open StringScripts.Parser (Scope)
open TypedArrayBrands (Reader Tokens)

def stmt (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word name :: .gt :: .lc ::
      .word "valueOf" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word counter :: .word "+=" :: .decimal 1 :: .semi :: .rc :: .rc :: .semi :: xs => do
    guard (env.safe name && env.mutableNames.contains counter)
    let b : Body := ⟨some counter,.give (.atom (.datum .undef))⟩
    return ((env.bind name true,.bind name true (.object [(Conversion.valueOfKey,.method b)])),xs)
  | ts => StringScripts.Parser.statement (library true) env ts

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,ts => do
    let ((scope,s),tail) ← stmt env ts
    return s :: (← statements n scope tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.statements ts.length {} (StringScripts.Parser.kinds false ts)
  guard (StringScripts.calls p)
  return p

end JsProof.Test262.StringAnnexSubstr
