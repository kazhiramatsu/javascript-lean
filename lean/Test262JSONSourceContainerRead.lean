import Test262JSONSourceContainerRun

/-! Each assertion operates on the indicated immutable binding or a
direct parse result. No fresh initializer depends on a prior value.
The names, scalar values, paths and source lists all come from tokens. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONSourceContainer
open Values (Text)
open Objects (Key)
open JSONSourceHelpers (Names parseCall helpers)
open JSONSourceClaim (Claim Want)
open BoundInvocation (Input Reader)
open PrototypeGlobals (finish)

abbrev lexAll := JSONSourceLex.lexAll

inductive Form where
  | names | same | array

def beginClaim (helper : String) : Reader Form
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => some (.same,ts)
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: ts => some (.array,ts)
  | .word name :: .lp :: ts => if name = helper then some (.names,ts) else none
  | _ => none

def items : Nat → Reader (List JSONDirect.Literal)
  | 0,_ => none
  | _+1,.rb :: rest => some ([],rest)
  | n+1,ts => do
    let (lit,rest) ← JSONDirect.literal ts
    match rest with
    | .rb :: tail => return ([lit],tail)
    | .comma :: tail =>
      let (vs,tail) ← items n tail
      return (lit::vs,tail)
    | _ => none

def want : Form → Reader Want
  | .same,.comma :: ts => do
    let (literal,ts) ← JSONDirect.literal ts
    return (.value literal,← finish ts)
  | .names,.comma :: .lb :: ts => do
    let (keys,.comma :: .str _ :: .rp :: .semi :: tail) ← JSONReviver.names 257 ts | none
    return (.names keys,tail)
  | .array,.comma :: .lb :: ts => do
    let (vals,ts) ← items 257 ts
    return (.array vals,← finish ts)
  | _,_ => none

def path : Nat → Reader (List Key)
  | 0,_ => none
  | n+1,ts => do
    if let some (k,tail) := JSONMember.field ts then
      let (more,left) ← path n tail
      return (k::more,left)
    return ([],ts)

def claims (helper binding : String) : Nat → Reader (List Claim)
  | 0,_ => none
  | n+1,ts => do
    if let some (form,.word name :: rest) := beginClaim helper ts then
      guard (name = binding)
      let (fields,rest) ← path 32 rest
      let (claim,rest) ← want form rest
      let (more,tail) ← claims helper binding n rest
      return (⟨fields,claim⟩::more,tail)
    return ([],ts)

def queries (names : Names) : Nat → List String → Input → Option Program
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,vars,.word "const" :: .word binding :: .eq :: ts => do
    guard (BoundInvocation.identifier binding && !vars.contains binding)
    let ((source,expected),.semi :: rest) ← parseCall names.factory ts | none
    let (checks,tail) ← claims names.keys binding 128 rest
    guard (!checks.isEmpty)
    return ⟨source,expected,checks⟩ :: (← queries names n (binding::vars) tail)
  | n+1,vars,ts => do
    let (form,ts) ← beginClaim names.keys ts
    let ((source,expected),ts) ← parseCall names.factory ts
    let (claim,ts) ← want form ts
    return ⟨source,expected,[⟨[],claim⟩]⟩ :: (← queries names n vars ts)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (names,ts) ← helpers (← JSONSourceLex.input tokens)
  let p ← queries names 128 [names.keys,names.factory] ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONSourceContainer
