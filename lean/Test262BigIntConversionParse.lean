import Test262BigIntConversionRead

/-! Complete Script reading. The sole automatic semicolon is between
an object initializer and the next assertion on a new line. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntConversion
open Parser (Tokens Scope statement)

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | token :: ts =>
    let ends := match token.kind with | .rc => true | _ => false
    let starts := match token.kind with | .word "assert" => true | _ => false
    let rest := token.kind :: kinds ends ts
    if closed && token.line && starts then .semi :: rest else rest

def readProgram : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,op),rest) ← statement env xs
    let tail ← readProgram n next rest
    match op with
    | some o => return o :: tail
    | none => return tail

def expects : Op → Bool
  | .expect .. => true
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := kinds false ts
  let program ← readProgram xs.length {} xs
  guard (program.any expects)
  return program

theorem has_call (read : parse ts = some program) : program.any expects = true := by
  obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp read
  rw [guard] at rest
  split at rest
  next checked => cases rest; exact checked
  next => cases rest

end JsProof.Test262.BigIntConversion
