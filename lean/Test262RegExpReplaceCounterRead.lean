import Test262RegExpReplaceCounterRun
import Test262RegExpArrowScan

/-! Both increment operators must be adjacent plus signs on the same
line as the operand. The return value must be on the return line, also
when the lexer cuts across either boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpReplaceCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpGlobalUpdate (Site Prepared prepare prepared)
open RegExpClosures (localVar write)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpStrictReset (safe binding beginScript)
open RegExpGlobalUpdate (position)
abbrev lexAll := RegExpArrowScan.lexAll

def startSite (bound : List String) (ts : Tokens) : Option ((String × Site) × Tokens) := do
  let ((name,c),tail) ← binding bound ts
  let (start,rest) ← position name tail
  return ((name,⟨c,start⟩),rest)

def template (s rx : String) : Reader Text
  | .word left :: .dot :: .word "replace" :: .lp :: .word pattern :: .comma ::
    .text r :: .rp :: .semi :: ts => do
    guard (s = left ∧ rx = pattern)
    return (r,ts)
  | _ => none

def counter (bound : List String) : Reader (String × Nat)
  | .word "var" :: .word name :: .gt :: .decimal n :: .semi :: ts => do
    guard (safe bound name && decide (n ≤ 9007199254740991))
    return ((name,n),ts)
  | _ => none

def callbackHead (s rx count : String) : Reader Unit
  | .word left :: .dot :: .word "replace" :: .lp :: .word pattern :: .comma ::
    .word "function" :: .lp :: .word formal :: .rp :: .lc :: ts => do
    guard (s = left ∧ rx = pattern ∧ safe [rx,count] formal = true)
    return ((),ts)
  | _ => none

def compare (rx count : String) : Reader Unit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .dot ::
    .word "lastIndex" :: .question :: .comma :: .word c :: .question :: .rp :: .semi :: ts => do
    guard (rx = id ∧ count = c)
    return ((),ts)
  | _ => none

def result : Reader Text
  | .word "return" :: .text r :: .semi :: .rc :: .rp :: .semi :: ts => some (r,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((s,input),xs) ← beginScript (ts.map Lex.Token.kind)
  let ((f,first),xs) ← startSite [s] xs
  let (tpl,xs) ← template s f xs
  let (before,xs) ← RegExpStrictReset.post f xs
  let ((g,second),xs) ← startSite [s,f] xs
  let ((name,n),xs) ← counter [s,f,g] xs
  let (_,xs) ← callbackHead s g name xs
  let (_,xs) ← compare g name xs
  let (reply,xs) ← result xs
  let (after,[]) ← RegExpStrictReset.post g xs | none
  return ⟨input,first,tpl,before,second,⟨name,n,reply⟩,after⟩

end JsProof.Test262.RegExpReplaceCounter
