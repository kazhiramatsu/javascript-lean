import Test262DynamicLengthLex

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicLength
open BoundInvocation (Reader Input)
open FunctionGate (finalCall)

def isKey (s : String) (k : Values.Text) := k == Assignments.ascii s

def endOwn (fn key : String) : Input → Option Input
  | .word x :: .dot :: .word "hasOwnProperty" :: .lp :: .str k :: .rp :: rest => do
    guard (x == fn && isKey key k)
    finalCall rest
  | _ => none

def owns (fn key : String) : Input → Option Input
  | .word "assert" :: .lp :: rest => endOwn fn key rest
  | _ => none

def readLength (fn : String) : Input → Option Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word x :: .dot :: .word "length" :: .comma :: .number n :: rest => do
    guard (x == fn)
    let [] ← finalCall rest | none
    return .equal n
  | _ => none

def removeLength (fn : String) : Input → Option Input
  | .word "delete" :: .word x :: .dot :: .word "length" :: .semi :: rest => do
    guard (x == fn)
    return rest
  | .word "assert" :: .lp :: .word "delete" :: .word x ::
      .dot :: .word "length" :: ts => do
    guard (x == fn)
    finalCall ts
  | _ => none

def polarity : Reader Bool
  | .bang :: ts => some (true,ts)
  | ts => some (false,ts)

def removed (fn : String) (ts : Input) : Option Action := do
  let .word "assert" :: .lp :: more ← removeLength fn ts | none
  let (neg,xs) ← polarity more
  let .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word x ::
    .dot :: .word "length" :: .comma :: .number n :: tail ← endOwn fn "length" xs | none
  guard (x == fn)
  let [] ← finalCall tail | none
  return .remove n neg

def enumerate (fn : String) : Input → Option Action
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" :: .word y :: .rp ::
    .lc :: .word "if" :: .lp :: .word z :: .word "#eq" :: .str k :: .rp :: .lc ::
    .word "var" :: .word v :: .eq :: .word "true" :: .semi :: .rc :: .rc ::
    .word "assert" :: .lp :: ts => do
    guard (BoundInvocation.distinct [fn,x,v] && y == fn && z == x && isKey "length" k)
    let (neg,.word w :: more) ← polarity ts | none
    guard (w == v)
    let [] ← finalCall more | none
    return .enumerated (!neg)
  | _ => none

def saved (fn key : String) : Reader String
  | .word "var" :: .word x :: .eq :: .word y :: .dot :: .word k :: .semi :: ts => do
    guard (BoundInvocation.distinct [fn,x] && y == fn && k == key)
    return (x,ts)
  | _ => none

end JsProof.Test262.DynamicLength
