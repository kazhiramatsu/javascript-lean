import Test262KeySequenceSyntax

/-! The ownership test reads each index exactly once. The length can
be saved or read on every iteration since the body is immutable.
The arithmetic loop checks a bounded prefix and then its explicit
tail assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.KeySequence
open KeyIteration (Request)
open BoundInvocation (Input Reader)
open FunctionGate (finalCall)

def ownBody (r : Request) (i : String) : Input → Bool
  | .word source :: .dot :: .word "hasOwnProperty" :: .lp :: .word dst ::
    .lb :: .word k :: .rb :: .rp :: tail =>
    source == r.source && dst == r.result && k == i &&
      match finalCall tail with
      | some [.rc] => true
      | _ => false
  | _ => false

def owner (r : Request) : Input → Option (List String)
  | .word "for" :: .lp :: .word "var" :: .word x :: .eq :: .number 0 :: .semi ::
    .word i :: .word "#less" :: .word dst :: .dot :: .word "length" :: .semi ::
    .word k :: .increment :: .rp :: .lc :: .word "assert" :: .lp :: ts => do
    guard (x == i && i == k && dst == r.result && ownBody r i ts)
    return [i]
  | .word "for" :: .lp :: .word "var" :: .word x :: .eq :: .number 0 :: .comma ::
    .word n :: .eq :: .word dst :: .dot :: .word "length" :: .semi ::
    .word i :: .word "#less" :: .word len :: .semi :: .word k :: .increment ::
    .rp :: .lc :: .word "assert" :: .lp :: .bang :: .bang :: ts => do
    guard (x == i && i == k && len == n && dst == r.result && ownBody r i ts)
    return [i,n]
  | _ => none

def searchBody (r : Request) (result index : String) :
    Input → Option (Values.Text × Input)
  | .word "if" :: .lp :: .word a :: .dot :: .word "hasOwnProperty" :: .lp ::
    .word b :: .lb :: .word i :: .rb :: .rp :: .both ::
    .word c :: .lb :: .word j :: .rb :: .same :: .str k :: .rp :: .lc ::
    .word flag :: .eq :: .word "true" :: .semi :: .rc :: .rc :: rest => do
    guard (a == r.source && b == r.result && c == r.result &&
      i == index && j == index && flag == result)
    return (k,rest)
  | _ => none

def counterBody (r : Request) (x y : String) : Reader Statement
  | .word "for" :: .lp :: .word i :: .eq :: .number 0 :: .semi ::
    .word j :: .word "#less" :: .number n :: .semi ::
    .word k :: .increment :: .rp :: .lc :: .word "assert" :: .dot ::
    .word "sameValue" :: .lp :: .word dst :: .lb :: .word p :: .rb :: .comma ::
    .word v :: .dot :: .word "toString" :: .lp :: .rp :: .comma :: .str _ :: .plus ::
    .word m :: .rp :: .semi :: .word w :: .addEq :: .number stride :: .semi :: .rc :: tail => do
    guard (x == i && x == j && x == k && x == p && x == m && y == v && y == w &&
      dst == r.result && decide (n ≤ 64))
    return (.numbers n 0 stride,tail)
  | _ => none

def statement (r : Request) : Reader (Statement × List String)
  | .word "var" :: .word x :: .eq :: .word "false" :: .semi :: ts => do
    let (i,more) ← KeyIteration.loopHead r.result ts
    let (value,rest) ← searchBody r x i more
    return ((.search x value,[x,i]),rest)
  | .word "var" :: .word x :: .semi :: .word "var" :: .word y ::
    .eq :: .number 0 :: .semi :: ts => do
    let (op,rest) ← counterBody r x y ts
    return ((op,[x,y]),rest)
  | ts => do
    let (op,rest) ← single r ts
    return ((op,op.part),rest)

def commands (r : Request) : Nat → Input → Option (List Statement × List String)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,ts => do
    let ((op,vars),more) ← statement r ts
    let (ops,extra) ← commands r n more
    return (op::ops,vars ++ extra)

def instructions (r : Request) (ts : Input) : Option (Goal × List String) := do
  if let some names := owner r ts then return (.allOwn,names)
  let (ops,names) ← commands r 64 ts
  guard (ops.any Statement.claim)
  return (.commands ops,names)

end JsProof.Test262.KeySequence
