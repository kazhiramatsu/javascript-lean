import Test262BigIntMethodFor

/-! Read all statements of a standalone Script. An assertion on
a new line following a closed call may start a new statement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntMethod
open TypedArrayBrands (Tokens)

abbrev lexAll := DataViewNumericScan.lexAll

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | token :: ts =>
    let ends := match token.kind with | .rp => true | _ => false
    let starts := match token.kind with | .word "assert" => true | _ => false
    let rest := token.kind :: kinds ends ts
    if closed && token.line && starts then .semi :: rest else rest

def readProgram : Nat → Parser.Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.word "for" :: xs => do
    let (body,tail) ← Parser.loopBody env xs
    return body :: (← readProgram n env tail)
  | n+1,env,xs => do
    if let some (next,tail) := Parser.declaration env xs then return ← readProgram n next tail
    let (stmt,tail) ← Parser.fixed env xs
    return stmt :: (← readProgram n env tail)

def uses : Statement → Bool
  | .typeOf .. => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := kinds false ts
  let p ← readProgram xs.length {} xs
  guard (p.any uses)
  return p

theorem has_method (accepted : parse ts = some p) : p.any uses = true := by
  obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp accepted
  rw [guard] at rest
  split at rest
  next yes => cases rest;exact yes
  next => cases rest

end JsProof.Test262.BigIntMethod
