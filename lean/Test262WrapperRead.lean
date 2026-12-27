import Test262WrapperSyntax

/-! Resolve the complete lexical groups before extending scope.
A provider assignment cannot target an undeclared variable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers.Parser
open TypedArrayBrands (Reader Tokens)

def command (family : Family) (env : Scope) (xs : Tokens) :
    Option ((Scope × Command) × Tokens) := do
  if let some ((next,e),tail) := install family env xs then return ((next,.edit e),tail)
  if let some (e,tail) := change family env xs then return ((env,.edit e),tail)
  let .word "assert" :: rest := xs | none
  let (stmt,tail) ← assertion env rest
  if let .test x _ _ := stmt then guard (x.family = family)
  return ((env,stmt),tail)

def commands (family : Family) : Nat → Scope → Tokens → Option (List Command)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,stmt),tail) ← command family env xs
    return stmt :: (← commands family n next tail)

def read (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map (·.kind)
  let family := match xs with | .word "const" :: _ => Family.bigint | _ => .symbol
  let body ← commands family xs.length {} xs
  guard (body.any Command.probes)
  return ⟨family,body⟩

end JsProof.Test262.Wrappers.Parser
