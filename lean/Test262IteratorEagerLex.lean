import Test262IteratorEagerRun

/-! Runtime tokens with distinct %, == and ===, and one closed
untagged template form whose two substitutions must be identifiers.
The internal operator markers contain punctuation that an ordinary
word token cannot contain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorEager
open JsProof.Test262.Runtime (Tokens)
open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '%','=' :: _ => none
  | '%',cs => some (.symbol (.word "%"),cs)
  | '=','=' :: '=' :: more => some (.symbol .same,more)
  | '=','=' :: more => some (.symbol (.word "=="),more)
  | c,cs => Runtime.Lex.read false line c cs

def interpolation : List Char → Option (String × List Char)
  | '$' :: '{' :: c :: cs => do
    let (.symbol (.word x),'}' :: rest) ← Runtime.Lex.read false false c cs | none
    guard (BoundInvocation.identifier x)
    return (x,rest)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'`' :: '(' :: ts => do
    let (x,'+' :: tail) ← interpolation ts | none
    let (y,')' :: '`' :: rest) ← interpolation tail | none
    return ⟨.word "`(+)",line⟩ :: ⟨.word x,false⟩ :: ⟨.word y,false⟩ :: (← scan n false rest)
  | n+1,line,c :: cs => do
    let (p,rest) ← piece line c cs
    let tail ← scan n p.after rest
    return p.emit line tail

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported eager iterator token"
  return ts

end JsProof.Test262.IteratorEager
