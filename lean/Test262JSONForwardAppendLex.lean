import Test262JSONForwardAppendRun
import Test262JSONSourceLex

/-! Template strings in the trace support three exact substitutions.
The four literal portions are ASCII, retained byte for byte. Each
substitution names its binding and can only invoke JSON.stringify on
the value. No template content is sent to a host evaluator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONForwardAppend
open JsProof.Test262.Runtime (Tokens)
open Values (Text)
open BoundInvocation (Input)

def chunk : List Char → Option (Text × List Char)
  | [] => none
  | c::cs => do
    if c.toNat = 96 || c.toNat = 36 then return ([],c::cs)
    guard (32 ≤ c.toNat && c.toNat < 127 && c.toNat != 92)
    let (text,rest) ← chunk cs
    return (c.toNat::text,rest)

def symbol : List Char → Option (String × List Char)
  | [] => none
  | c::cs => do
    guard (idStart c)
    let (.symbol (.word name),rest) ← Runtime.Lex.read false false c cs | none
    return (name,rest)

def formatTokens (cs : List Char) : Option (Input × List Char) := do
  let (a,'$'::'{'::cs) ← chunk cs | none
  let (k,'}'::cs) ← symbol cs | none
  let (b,'$'::'{'::cs) ← chunk cs | none
  let ("JSON",'.'::cs) ← symbol cs | none
  let ("stringify",'('::cs) ← symbol cs | none
  let (v,')'::'}'::cs) ← symbol cs | none
  let (c,'$'::'{'::cs) ← chunk cs | none
  let (origin,'}'::cs) ← symbol cs | none
  let (d,endQuote::tail) ← chunk cs | none
  guard (endQuote.toNat = 96)
  return ([.word "#trace",.str a,.word k,.str b,.word v,.str c,.word origin,.str d],tail)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if c.toNat = 96 then
      let (xs,tail) ← formatTokens cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false tail)
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonForward" "unsupported JSON reviver observer token"

end JsProof.Test262.JSONForwardAppend
