import Test262DynamicLengthRun

/-! Two extra tokens are needed by the legacy probes. Their marker
strings cannot be Script identifiers. A quoted operator, a comment
or two equality tokens separated by whitespace cannot produce one. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLength
open JsProof.Test262.Runtime (Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::cs => do
    return ⟨.word "#neq",line⟩ :: (← scan n false cs)
  | n+1,line,'='::'='::'='::cs => do
    return ⟨.same,line⟩ :: (← scan n false cs)
  | n+1,line,'='::'='::cs => do
    return ⟨.word "#eq",line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan n part.after tail
    return part.emit line ts

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported dynamic function property syntax"
  return ts

theorem contiguous (line : Bool) : scan 6 line ['!',' ','=','='] = some [⟨.bang,line⟩,⟨.word "#eq",false⟩] := by rfl

end JsProof.Test262.DynamicLength
