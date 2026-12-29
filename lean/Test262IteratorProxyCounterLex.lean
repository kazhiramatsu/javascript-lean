import Test262IteratorProxyCounterRun

/-! The handler uses the restricted interpolation grammar. The
expectation is a plain multiline template with no substitutions
or escapes. No expected entry is used as a trap or as a limit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyCounter
open JsProof.Test262.Runtime (Tokens)

def logLiteral : List Char → Option (Values.Text × List Char)
  | [] => none
  | '`' :: cs => some ([],cs)
  | c :: cs => do
    guard (c.isAlpha || c == ' ' || c == ':' || c == '\n')
    let (xs,rest) ← logLiteral cs
    return (c.toNat :: xs,rest)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'`' :: t => do
    if let some ((k,x),rest) := IteratorTrap.template t then
      return IteratorTrap.marker k x line (← scan n false rest)
    let (xs,tail) ← logLiteral t
    return ⟨.str xs,line⟩ :: (← scan n false tail)
  | _+1,_,'<' :: '=' :: _ | _+1,_,'<' :: '<' :: _ => none
  | n+1,line,'<' :: t => do
    return ⟨.word "<",line⟩ :: (← scan n false t)
  | n+1,line,c :: cs => do
    let (p,rest) ← IteratorTrap.piece line c cs
    let tail ← scan n p.after rest
    return p.emit line tail

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported counter token"
  return ts

end JsProof.Test262.IteratorProxyCounter
