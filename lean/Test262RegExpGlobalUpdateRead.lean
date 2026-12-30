import Test262RegExpGlobalUpdateRun

/-! Resolve every var and callback reference before erasing its
spelling. The callback contains one assertion about the sole formal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpGlobalUpdate
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpStrictReset (Method protocol dispatch)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpStrictReset (safe binding beginScript post)
abbrev lexAll := RegExpUnicodeScan.lexAll

def position (rx : String) : Reader Nat
  | .word id :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: ts => do
    guard (rx = id ∧ n ≤ 9007199254740991)
    return (n,ts)
  | _ => none

def array (s rx : String) : Reader String
  | .word "var" :: .word name :: .gt :: .word id :: .dot :: .word "match" ::
    .lp :: .word pat :: .rp :: .semi :: ts => do
    guard (safe [s,rx] name && decide (s = id ∧ rx = pat))
    return (name,ts)
  | _ => none

def count (name : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .dot ::
    .word "length" :: .comma :: .decimal n :: .rp :: .semi :: ts => do
    guard (name = id ∧ n ≤ 4294967295)
    return (n,ts)
  | _ => none

def argument (formal : String) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .comma ::
    .text s :: .rp :: .semi :: .rc :: .rp :: .semi :: ts => do
    guard (formal = id)
    return (s,ts)
  | _ => none

def callback (name : String) : Reader Text
  | .word arr :: .dot :: .word "forEach" :: .lp :: .word "function" ::
    .lp :: .word v :: .rp :: .lc :: ts => do
    guard (name = arr ∧ safe [] v = true)
    argument v ts
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let ((s,input),xs) ← beginScript (ts.map Lex.Token.kind)
  let ((rx,c),xs) ← binding [s] xs
  let (start,xs) ← position rx xs
  let (name,xs) ← array s rx xs
  let (n,xs) ← count name xs
  let (item,xs) ← callback name xs
  let (v,[]) ← post rx xs | none
  return ⟨input,⟨c,start⟩,n,item,v⟩

end JsProof.Test262.RegExpGlobalUpdate
