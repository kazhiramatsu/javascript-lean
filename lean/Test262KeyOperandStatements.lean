import Test262KeyOperandSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.KeyOperand

def call : Reader Request
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma :: ts => do
    let (a,.comma :: .lc :: .rc :: .rp :: .semi :: rest) ← argument ts | none
    return (⟨.define,x,a⟩,rest)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word x :: .comma :: ts => do
    let (a,.rp :: .semi :: rest) ← argument ts | none
    return (⟨.read,x,a⟩,rest)
  | _ => none

def request : Reader (Request × Bool × Option String)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (r,.rc :: .rp :: .semi :: rest) ← call ts | none
    return ((r,true,none),rest)
  | .word "var" :: .word x :: .eq :: ts => do
    let (⟨.read,y,a⟩,rest) ← call ts | none
    return ((⟨.read,y,a⟩,false,some x),rest)
  | ts => do
    let (⟨.define,y,a⟩,rest) ← call ts | none
    return ((⟨.define,y,a⟩,false,none),rest)

def message : Tokens → Option Tokens
  | .comma :: .str _ :: .rp :: .semi :: xs
  | .rp :: .semi :: xs => some xs
  | _ => none

def evidence (desc : Option String) : Reader Test
  | .word "assert" :: .lp :: .word x :: .dot :: .word "hasOwnProperty" :: .lp ::
      .str k :: .rp :: ts => do return (.owns x k,← message ts)
  | .word "assert" :: .lp :: .word "typeof" :: .word d :: .different :: .str s :: ts => do
    guard (desc == some d && s == Assignments.ascii "undefined")
    return (.defined,← message ts)
  | .word "assert" :: .lp :: .word x :: ts => do return (.marker x true,← message ts)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word d :: .dot ::
      .word "value" :: .comma :: ts => do
    guard (desc == some d)
    let (v,more) ← scalar ts
    return (.value v,← message more)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .comma :: ts => do
    let (.flag b,more) ← scalar ts | none
    return (.marker x b,← message more)
  | _ => none

def suffixTests (desc : Option String) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (e,xs) ← evidence desc ts
    return e :: (← suffixTests desc n xs)

end JsProof.Test262.KeyOperand
