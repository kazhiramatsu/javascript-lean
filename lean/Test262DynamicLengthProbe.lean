import Test262DynamicLengthTerms

/-! The helper profile checks the entire read, probe, catch and
post-check sequence. The saved binding cannot replace the function,
an intrinsic or a helper. The catch branch must propagate failures of
the assertions, including the diagnostic after the expected TypeError. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DynamicLength
open BoundInvocation (Reader Input)
open FunctionGate (finalCall)

def caught : Reader String
  | .word "catch" :: .lp :: .word x :: .rp :: .lc ::
    .word "if" :: .lp :: .word y :: .word "instanceof" :: .word "Test262Error" :: .rp ::
    .lc :: .word "throw" :: .word z :: .semi :: .rc :: ts => do
    guard (BoundInvocation.identifier x && y == x && z == x)
    return (x,ts)
  | _ => none

def diagnostic : Input → Option Input
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .str _ ::
    .rp :: .semi :: .rc :: rest => some rest
  | _ => none

def lockedQuery (fn : String) (ts : Input) : Option Action := do
  let (v,.word "verifyNotConfigurable" :: .lp :: .word x :: .comma :: .str k ::
    .rp :: .semi :: .word "try" :: .lc :: .word "assert" :: .dot ::
    .word "sameValue" :: .lp :: .word "delete" :: .word y :: .dot ::
    .word "prototype" :: .comma :: .word "false" :: more) ← saved fn "prototype" ts | none
  guard (x == fn && y == fn && isKey "prototype" k)
  let .rc :: tail ← finalCall more | none
  let (e,.word "assert" :: .lp :: .word z :: .word "instanceof" ::
    .word "TypeError" :: xs) ← caught tail | none
  guard (z == e)
  let .rc :: .word "if" :: .lp :: .word a :: .dot :: .word "prototype" ::
    .word "#neq" :: .word b :: .rp :: .lc :: rest ← finalCall xs | none
  guard (a == fn && b == v)
  let [] ← diagnostic rest | none
  return .fixedPrototype

def writeProbe (fn v : String) : Input → Option Input
  | .word "verifyNotWritable" :: .lp :: .word x :: .comma :: .str k :: .comma ::
    .word "null" :: .comma :: .word "function" :: .lp :: .rp :: .lc :: .rc ::
    .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word y :: .dot :: .word "length" :: .comma :: .word savedName :: rest => do
    guard (x == fn && y == fn && isKey "length" k && savedName == v)
    finalCall rest
  | _ => none

def writableQuery (fn : String) (ts : Input) : Option Action := do
  let (v,more) ← saved fn "length" ts
  let .word "try" :: .lc :: .word x :: .dot :: .word "length" ::
    .lp :: .rp :: .semi :: rest ← writeProbe fn v more | none
  let (_,.rc :: .word "if" :: .lp :: .word y :: .dot :: .word "length" ::
    .word "#neq" :: .number n :: .rp :: .lc :: tail) ← caught (← diagnostic rest) | none
  guard (x == fn && y == fn)
  let [] ← diagnostic tail | none
  return .readOnly n

end JsProof.Test262.DynamicLength
