import Test262RegExpBufferStartCases

/-! Every reset has one following test of the same variable. The
replacement path admits a primitive input, a literal RegExp and a
primitive template. There are no callbacks or prototype mutations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (holder index Pristine Frame Created Built recognized recognize)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpTemplate (path text initial site)
open StringFlags (prototype)
open StringMatchIterator (builtinExec)

open RegExpBufferTable (Kinds literal query)

abbrev lexAll := RegExpArrowScan.lexAll

def test : Kinds → Option (Bool × Text × Text × Kinds)
  | .bang :: .word "re" :: .dot :: .word "test" :: .lp :: .text s :: .rp ::
      .comma :: .text msg :: .rp :: .semi :: rest => some (false,s,msg,rest)
  | .word "re" :: .dot :: .word "test" :: .lp :: .text s :: .rp ::
      .comma :: .text msg :: .rp :: .semi :: rest => some (true,s,msg,rest)
  | _ => none

def attempt : Kinds → Option (Attempt × Kinds)
  | .word "re" :: .dot :: .word "lastIndex" :: .gt :: .decimal i :: .semi ::
      .word "assert" :: .lp :: t => do
    let (truth,s,msg,rest) ← test t
    return (⟨i,s,truth,msg⟩,rest)
  | _ => none

def changes : Nat → Kinds → Option (List Attempt × Kinds)
  | 0,_ => none
  | n+1,ts => do
    let (first,t) ← attempt ts
    match t with
    | .word "re" :: .dot :: _ => do
      let (next,rest) ← changes n t
      return (first :: next,rest)
    | _ => some ([first],t)

def reset (decl : Bool) : Kinds → Option (Block × Kinds)
  | .gt :: .word raw :: .semi :: t => do
    let (src,f) ← literal raw
    let (xs,rest) ← changes 16 t
    return (.update decl ⟨src,f⟩ xs,rest)
  | _ => none

def block : Kinds → Option (Block × Kinds)
  | .word "var" :: .word "re" :: t => reset true t
  | .word "re" :: t => reset false t
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text subject ::
      .dot :: .word "replace" :: .lp :: .word raw :: .comma :: .text template ::
      .rp :: .comma :: .text answerText :: .comma :: .text msg :: .rp :: .semi :: t => do
    let (src,f) ← literal raw
    return (.swap ⟨⟨src,f⟩,subject,template,answerText,msg⟩,t)
  | ts => (query ts).map fun pair => (.ask pair.1,pair.2)

def many : Nat → Kinds → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← block ts
    return q :: (← many n t)

def parse (ts : Lex.Tokens) : Option Program := do
  let h :: t ← many ts.length (ts.map Lex.Token.kind) | none
  return h :: t

end JsProof.Test262.RegExpBufferStart
