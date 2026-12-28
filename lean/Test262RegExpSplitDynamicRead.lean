import Test262RegExpSplitDynamicDecl

/-! Read the entire history. A returned array can only be assigned
in the final call and all remaining observations of that variable
must be parsed by the dedicated result reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpSplitDynamic
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)
open RegExpSplitBorrow.Parser (request)

def mutation (s : Scope) : Reader (String × Expr)
  | .word name :: .gt :: xs => do
    guard (s.variables.contains name)
    let (v,.semi :: tail) ← expr s xs | none
    return ((name,v),tail)
  | _ => none

def checks (s : Scope) (out : Option String) : Nat → Reader (List Check)
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .comma :: xs => do
    guard (s.variables.contains id ∧ out ≠ some id)
    let (d,tail) ← literal xs
    let (cs,rest) ← checks s out n (← close none tail)
    return ((id,d) :: cs,rest)
  | _,xs => some ([],xs)

def resultName (s : Scope) : Tokens → Option String
  | .word name :: .gt :: _ => if s.variables.contains name then some name else none
  | _ => none

def row (s : Scope) (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (update,xs) := match mutation s ts with
    | some (x,tail) => (some x,tail)
    | none => (none,ts)
  let target := resultName s xs
  let (call,tail) ← request name target xs
  let (goals,rest) ← checks s target tail.length tail
  guard (target.isNone || rest.isEmpty)
  return (⟨update,call,goals⟩,rest)

def rows (s : Scope) (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (r,tail) ← row s name xs
    return r :: (← rows s name k tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let ((s,decls),tail) ← declarations {} [] ts.length ts
  let name ← s.receiver
  let (target,tail) ← factory s name tail
  let body ← rows s name tail.length tail
  guard (!body.isEmpty)
  return ⟨decls,name,target,body⟩

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpSplitDynamic
