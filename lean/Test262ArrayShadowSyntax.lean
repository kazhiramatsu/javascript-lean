import Test262ArrayShadowData

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ArrayShadow
open Objects
open KeyOperand (K Tokens Reader)
open DescriptorScripts (string undef)

def action : Reader Command
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: ts => do
    let (obj,.comma :: xs) ← target ts | none
    let (key,.comma :: ys) ← asName xs | none
    let (desc,.rp :: .semi :: rest) ← descriptor ys | none
    return (.act (.evaluate (.apply (.define false) obj (string key) desc)),rest)
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: ts => do
    let (obj,.comma :: .lc :: xs) ← target ts | none
    let (desc,.rp :: .semi :: rest) ← properties 16 .literal [] xs | none
    return (.act (.evaluate (.apply .defineMany obj desc undef)),rest)
  | .word "Object" :: .dot :: .word "preventExtensions" :: .lp :: ts => do
    let (obj,.rp :: .semi :: rest) ← target ts | none
    return (.act (.evaluate (.apply .prevent obj undef undef)),rest)
  | .word "Array" :: .dot :: .word "prototype" :: .lb :: ts => do
    let (k,.rb :: .eq :: xs) ← asName ts | none
    guard ((Key.string k).arrayIndex.isSome)
    let (v,.semi :: rest) ← scalar xs | none
    return (.act (.write (.name intrinsic) (string k) (.scalar v)),rest)
  | ts => declaration ts

def block : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,.rc :: .rp :: .semi :: ts => some ([],ts)
  | n+1,ts => do
    let (c,more) ← action ts
    let (cs,rest) ← block n more
    return (c::cs,rest)

def sample : Reader Term := fun ts => do
  let (obj,more) ← target ts
  match more with
  | .dot :: .word "length" :: xs => return (.member obj (string (Assignments.ascii "length")),xs)
  | .dot :: .word "hasOwnProperty" :: .lp :: xs =>
    let (k,.rp :: tail) ← asName xs | none
    return (.apply .own obj (string k) undef,tail)
  | .lb :: xs =>
    let (k,.rb :: tail) ← asName xs | none
    return (.member obj (string k),tail)
  | _ => none

def actual : Reader Term
  | .word "typeof" :: ts => do
    let (e,rest) ← sample ts
    return (.typeOf e,rest)
  | ts => sample ts

def endAssert : Tokens → Option Tokens
  | .comma :: .str _ :: .rp :: .semi :: tail | .rp :: .semi :: tail => some tail
  | _ => none

def one : Reader Step
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (cs,rest) ← block 32 ts
    guard (!cs.isEmpty)
    return (.throws cs,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (e,.comma :: xs) ← actual ts | none
    let (v,ys) ← scalar xs
    return (.inspect (.same false e (.scalar v)),← endAssert ys)
  | .word "assert" :: .lp :: ts => do
    let (e,xs) ← sample ts
    let .apply .own .. := e | none
    return (.inspect (.check e),← endAssert xs)
  | ts => do
    let (c,rest) ← action ts
    return (.perform c,rest)

def collect : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,rest) ← one ts
    return s :: (← collect n rest)

end JsProof.Test262.ArrayShadow
