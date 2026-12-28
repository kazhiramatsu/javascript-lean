import Test262RegExpSubclassSyntax

/-! Bind each nested row to the actual constructor and
String.prototype.replaceAll invocation. Both assertions use the
diagnostic template built solely from primitive values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSubclassReplace
abbrev lexAll := RegExpEscapeLoopScan.lexAll

namespace Parser
open RegExpSubclass.Syntax (Tokens Reader)

def loopStart : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "const" :: .lb :: .lb ::
      .word "reStr" :: .comma :: .word "flags" :: .rb :: .comma ::
      .word "thisValue" :: .comma :: .word "replaceValue" :: .comma ::
      .word "expected" :: .rb :: .word "of" :: .word "samples" :: .rp :: .lc :: xs => some xs
  | _ => none

def instantiate : Tokens → Option Tokens
  | .word "const" :: .word "searchValue" :: .gt :: .word "new" :: .word "RE" ::
      .lp :: .word "reStr" :: .comma :: .word "flags" :: .rp :: .semi :: xs => some xs
  | _ => none

def invoke : Tokens → Option Tokens
  | .word "const" :: .word "actual" :: .gt :: .word "thisValue" :: .dot ::
      .word "replaceAll" :: .lp :: .word "searchValue" :: .comma ::
      .word "replaceValue" :: .rp :: .semi :: xs => some xs
  | _ => none

def count : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "called" ::
      .comma :: .decimal n :: .comma :: .word "message" :: .rp :: .semi :: xs => some (n,xs)
  | _ => none

def compare : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "actual" ::
      .comma :: .word "expected" :: .comma :: .word "message" :: .rp :: .semi :: xs => some xs
  | _ => none

def caption := "sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')"

end Parser

open RegExpSubclass.Syntax (kinds declaration batch introLoop reset message loopEnd)

def parse (ts : Lex.Tokens) : Option Program := do
  let (thrown,ts) ← declaration (← kinds ts)
  let (rows,ts) ← batch "samples" none ts
  guard (!rows.isEmpty)
  let entered ← Parser.loopStart (← introLoop ts)
  let instanceReady ← Parser.instantiate entered
  let invoked ← Parser.invoke (← reset instanceReady)
  let (n,ts) ← Parser.count (← message Parser.caption invoked)
  let [] ← loopEnd (← Parser.compare ts) | none
  return ⟨thrown,n,rows⟩

end JsProof.Test262.RegExpSubclassReplace
