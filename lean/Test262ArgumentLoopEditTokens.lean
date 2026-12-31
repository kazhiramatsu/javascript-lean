import Test262ArgumentLoopEditOuter
import Test262RuntimeLex

/-! Add the two contiguous tokens used by the loops to the existing Runtime lexer. A strict-equality token cannot masquerade as the abstract-equality branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

open JsProof.Test262.Runtime (Tokens Lexeme)

def piece (line : Bool) : Char → List Char → Option (JsProof.Test262.Runtime.Lex.Part × List Char)
  | '=', '='::'='::_ => none
  | '=', '='::cs => some (.symbol (.word "=="),cs)
  | '<',cs => some (.symbol (.word "<"),cs)
  | c,cs => JsProof.Test262.Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (token,rest) ← piece line c cs
    let tail ← scan n token.after rest
    return token.emit line tail

def lexAll (s : String) : JsProof.Result Tokens :=
  let cs := bytes s
  match scan (cs.length+1) false cs with
  | none => JsProof.reject "argumentLoopEdit" "unsupported loop token"
  | some ts => .ok ts



def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def number : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::ts => some (n,ts)
  | _ => none

def limit (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<"] ts)
  let ⟨.semi,_⟩::⟨.word "i",_⟩::⟨.increment,false⟩::⟨.rp,_⟩::t := t | none
  return (n,t)

def patch (ts : Tokens) : Option (Edit × Tokens) := do
  let (k,t) ← number (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "arguments",.comma] ts)
  let (n,t) ← number (← take [.comma,.lc,.word "value",.colon] t)
  return (⟨k,n⟩,← take [.rc,.rp,.semi] t)

def assertion (ts : Tokens) : Option (Nat × Tokens) := do
  let (k,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "arguments",.lb] ts)
  return (k,← take [.rb,.comma] t)

end JsProof.Test262.ArgumentLoopEdit
