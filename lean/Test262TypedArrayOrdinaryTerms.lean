import Test262TypedArrayOrdinaryTargets

/-! Only expressions executed within assert.throws carry an expected
abrupt completion. Bare deletes of a temporary prototype property must
succeed. A detach can reference only the current receiver's buffer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayOrdinary.Parser
open TypedArrayBrands (Reader Tokens)

def closure : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .word "=>" :: .lc :: xs => some xs
  | _ => none

def raises (s : Scope) : Reader Action
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "Test262Error" :: .comma :: xs => do
    let ((false,k),xs) ← target s (← closure xs) | none
    match xs with
    | .semi :: .rc :: .rp :: .semi :: tail => return (.property false k .get failure,tail)
    | .gt :: xs =>
      let (value,.semi :: .rc :: .rp :: .semi :: tail) ← literal s xs | none
      return (.property false k (.put value) failure,tail)
    | _ => none
  | _ => none

def instruction (s : Scope) : Reader Action
  | .word "assert" :: .dot :: .word "throws" :: xs =>
      raises s (.word "assert" :: .dot :: .word "throws" :: xs)
  | .word "assert" :: xs => sameValue s (.word "assert" :: xs)
  | .word "Object" :: xs => define s (.word "Object" :: xs)
  | .word "$DETACHBUFFER" :: xs => do
    let (true,rest) ← TypedArrayIndex.Parser.detach s.view (.word "$DETACHBUFFER" :: xs) | none
    return (.detach,rest)
  | .word "delete" :: xs => do
    let ((true,k),.semi :: rest) ← target s xs | none
    return (.property true k .erase (.normal (flag true)),rest)
  | xs => assignment s xs

def instructions (s : Scope) : Nat → Reader (Scope × Bool × List Action)
  | 0,_ => none
  | _+1,.rc :: rest => some ((s,false,[]),rest)
  | n+1,xs => do
    if let some (next,tail) := bind s xs then
      return ← instructions next n tail
    let assertion := match xs with | .word "assert" :: _ => true | _ => false
    let (a,xs) ← instruction s xs
    let ((final,later,rest),tail) ← instructions s n xs
    return ((final,assertion || later,a :: rest),tail)

def detaches : Action → Bool
  | .detach => true
  | _ => false

end JsProof.Test262.TypedArrayOrdinary.Parser
