import Test262StringHookInputs

/-! Compare each observed argument, the length, the original pattern
identity, and the sentinel result. No free identifiers are resolved
from the host. Optional assertion messages are string literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringHook.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Values (Datum)

def count (n : Names) : Reader (Option Nat)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma ::
      .decimal value :: xs => do
    guard (name = n.count ∧ value ≤ 9007199254740991)
    return (some value,← close none xs)
  | xs => some (none,xs)

def identity (n : Names) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .comma ::
      .word b :: xs => do
    guard (a = n.thisVal ∧ b = n.pattern)
    let .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word arg ::
      .comma :: .word "undefined" :: tail ← close none xs | none
    guard (arg = n.args)
    close none tail
  | _ => none

def length (n : Names) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word arg :: .dot ::
      .word "length" :: .comma :: .decimal value :: xs => do
    guard (arg = n.args ∧ value ≤ 9007199254740991)
    return (value,← close none xs)
  | _ => none

def entries (known : Alias) (n : Names) (i : Nat) : Nat → Tokens → Option (List Datum)
  | _,[] => some []
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word arg :: .lb ::
      .decimal index :: .rb :: .comma :: xs => do
    guard (arg = n.args ∧ index = i)
    let (value,rest) ← datum known xs
    return value :: (← entries known n (i+1) k (← close none rest))
  | _,_ => none

def recorded (n : Names) (selector : Symbols.Constant) (ts : Tokens) : Option Program := do
  let (known,.word "assert" :: .dot :: .word "sameValue" :: .lp :: xs) ← alias n ts | none
  let ((m,s,d),.comma :: .word ret :: rest) ← invocation known n.pattern selector xs | none
  guard (ret = n.result)
  let (calls,rest) ← count n (← close none rest)
  let (size,tail) ← length n (← identity n rest)
  let values ← entries known n 0 tail.length tail
  guard (values.length = size)
  return ⟨m,s,d,.record ⟨calls,size,values⟩⟩

def abrupt (name : String) (selector : Symbols.Constant) (mode : Body) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "Test262Error" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((m,s,d),rest) ← invocation none name selector xs
    let [] ← close none (← BigIntMethod.Parser.blockEnd rest) | none
    return ⟨m,s,d,mode⟩
  | _ => none

end JsProof.Test262.StringHook.Parser
