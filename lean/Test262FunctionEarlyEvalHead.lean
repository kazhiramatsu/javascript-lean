import Test262FunctionEarlyEvalParameters

/-! An arrow separated by a line terminator cannot continue the
preceding cover form. Inserting a semicolon cannot start a new
statement at an arrow token. Methods use their own unique head. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

def declaration : Tokens → Option (Head × Tokens)
  | ⟨.word "function",_⟩::⟨.word f,_⟩::ts => do
    guard (name f)
    let (xs,t) ← parameters ts
    let (body,rest) ← statement t
    return (⟨.ordinary,xs,body,false⟩,rest)
  | _ => none

def ending : Tokens → Bool
  | [] | [⟨.semi,_⟩] => true
  | _ => false

def method (ts : Tokens) : Option Head := do
  let ⟨.lp,_⟩::⟨.lc,_⟩::⟨.word n,_⟩::rest := ts | none
  guard (name n)
  let (xs,t) ← parameters rest
  let (body,⟨.rc,_⟩::⟨.rp,_⟩::tail) ← statement t | none
  guard (ending tail)
  return ⟨.method,xs,body,false⟩

def cover : Tokens → Option (List Item × Tokens)
  | ⟨.word x,_⟩::xs => if name x then some ([.simple x],xs) else none
  | ts => parameters ts

def arrow (ts : Tokens) : Option Head := do
  let (xs,⟨.arrow,line⟩::rest) ← cover ts | none
  let (body,tail) ← statement rest
  guard (ending tail)
  return ⟨.arrow,xs,body,line⟩

def recognize (ts : Tokens) : Option Head := do
  match ts with
  | ⟨.word "function",_⟩::_ =>
    let (h,tail) ← declaration ts
    guard (ending tail)
    return h
  | ⟨.lp,_⟩::⟨.lc,_⟩::_ => method ts
  | _ => arrow ts

def read (s : Text) := (nested s).bind recognize

theorem analyzed (ok : read s = some h) :
    ∃ ts, Inside s ts ∧ recognize ts = some h := by
  obtain ⟨ts,lexed,parsed⟩ := bind_some_iff.mp ok
  exact ⟨ts,inside lexed,parsed⟩

end JsProof.Test262.FunctionEarlyEval
