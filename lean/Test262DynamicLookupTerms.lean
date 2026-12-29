import Test262DynamicLookupRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Reader Input scalar)

-- The otherwise unused bang token denotes one adjacent !== punctuator.
-- A standalone ! is rejected, including before whitespace or comments.
def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!' :: '=' :: '=' :: cs => do
    return ⟨.bang,line⟩ :: (← scan n false cs)
  | _+1,_,'!' :: _ => none
  | n+1,line,c :: cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    match part with
    | .space after => scan n after tail
    | .symbol item => do return ⟨item,line⟩ :: (← scan n false tail)

def lexAll (s : String) : Result Tokens := do
  let chars := bytes s
  let some ts := scan (chars.length + 1) true chars
    | reject "syntax" "unsupported dynamic global lookup"
  return ts

theorem scanned {s : String} {ts : Tokens} (lex : lexAll s = .ok ts) :
    scan ((bytes s).length + 1) true (bytes s) = some ts := by
  dsimp only [lexAll] at lex
  cases step : scan ((bytes s).length + 1) true (bytes s) with
  | none => rw [step] at lex; cases lex
  | some items => rw [step] at lex; cases lex; rfl

def receive (ts : Input) : Option (Receiver × Input) := do
  if let some (d,t) := scalar ts then return (.literal d,t)
  let .word x :: tail := ts | none
  if x == "this" then return (.current,tail)
  guard (BoundInvocation.identifier x)
  return (.variable x,tail)

def entries : Nat → Reader Fields
  | 0,_ => none
  | n+1,.word x :: .colon :: ts => do
    let (d,rest) ← scalar ts
    match rest with
    | .rc :: tail => return ([(x,d)],tail)
    | .comma :: more =>
      let (xs,tail) ← entries n more
      return ((x,d) :: xs,tail)
    | _ => none
  | _+1,_ => none

def term : Reader Term
  | .word "Function" :: .dot :: .word "call" :: .lp :: ts => do
    let (receiver,.comma :: .str s :: .rp :: tail) ← receive ts | none
    return (.make receiver s,tail)
  | .word f :: .lp :: .rp :: ts => do
    guard (BoundInvocation.identifier f)
    return (.run f,ts)
  | .lc :: ts => do
    let (xs,rest) ← entries ts.length ts
    guard (BoundInvocation.distinct (xs.map Prod.fst))
    return (.literal xs,rest)
  | ts => do
    let (r,rest) ← receive ts
    return (.basic r,rest)

end JsProof.Test262.DynamicLookup
