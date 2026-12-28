import Test262RegExpSubclassCallbackSyntax
import Test262RegExpSubclassCallbackCuts

/-! Read both entire loops. Flags come from the respective
constructor call. Goal rows come from the trailing assertions.
Neither is inferred from the name of a sample table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSubclassCallback

abbrev lexAll := RegExpEscapeLoopScan.lexAll
namespace Parser
open RegExpSubclass.Syntax (Tokens Reader)
open RegExpSubclass (ascii)

def calls : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "called" ::
      .comma :: .decimal n :: .comma :: .word "`" :: .text s :: .rp :: .semi :: xs =>
    if s = ascii "called -- ${message}" then some (n,xs) else none
  | _ => none

def result : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "actual" ::
      .comma :: .word "expected" :: .comma :: .word "`" :: .text s :: .rp :: .semi :: xs =>
    if s = ascii "actual -- ${message}" then some xs else none
  | _ => none

def count : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "calls" :: .dot :: .word "length" :: .comma :: .decimal n ::
      .comma :: .word "`" :: .text s :: .rp :: .semi :: xs =>
    if s = ascii "calls.length -- ${message}" then some (n,xs) else none
  | _ => none

def array : Reader Expected
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "calls" ::
      .lb :: .decimal i :: .rb :: .comma :: .lb :: .word "t" :: .comma ::
      .text s :: .comma :: .text c :: .comma :: .decimal pos :: .comma ::
      .word "thisValue" :: .rb :: .rp :: .semi :: xs => some (⟨i,s,c,pos⟩,xs)
  | _ => none

def arrays : Nat → Reader (List Expected)
  | _,.word "count" :: ts => some ([],.word "count" :: ts)
  | n+1,ts => do
    let (a,xs) ← array ts
    let (as,tail) ← arrays n xs
    return (a :: as,tail)
  | _,_ => none

def batch (name : String) (start : Tokens → Option Tokens) (ts : Tokens) :
    Option (Batch × Tokens) := do
  let (rows,ts) ← RegExpSubclass.Syntax.batch name (some []) ts
  let (f,ts) ← flags (← loop name (← start ts))
  let ts ← invoke (← RegExpSubclass.Syntax.reset (← create ts))
  let (n,ts) ← calls (← message f ts)
  let (k,ts) ← count (← result ts)
  let (indices,tail) ← arrays 48 ts
  let rest ← RegExpSubclass.Syntax.loopEnd tail
  guard (!rows.isEmpty)
  return (⟨rows.map (fun r => {r with flags := f}),n,k,indices⟩,rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (thrown,ts) ← RegExpSubclass.Syntax.declaration (← RegExpSubclass.Syntax.kinds ts)
  let ts ← Parser.log (← Parser.closure (← Parser.binding ts))
  let (first,ts) ← Parser.batch "samples" RegExpSubclass.Syntax.introLoop ts
  let (second,[]) ← Parser.batch "samplesSticky" Parser.first ts | none
  return ⟨thrown,first,second⟩

end JsProof.Test262.RegExpSubclassCallback
