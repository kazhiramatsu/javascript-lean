import Test262StringCoercionScope
import Test262StringSplitOrderTerms
import Test262StringCalls

/-! Restrict each initializer to a closed ordinary object or a closed
value. Later uses may refer directly to an earlier binding. No nested
conversion of a named user object is hidden in argument evaluation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCoercion.Parser
open TypedArrayBrands (Tokens Reader)
open StringScripts.Parser (Scope)
open StringCalls (Input Target)

def declaration (name : String) : Reader Decl
  | .lc :: xs => do
    let (entries,tail) ← StringSplitOrder.Parser.entries [] 4 xs
    return (.literal name entries,tail)
  | xs => do
    let (v,tail) ← StringSplit.Parser.receiver xs
    return (.bind name v,tail)

def declarations (env : Scope) : Nat → Reader (List Decl × Scope)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .word "var" :: .word name :: .gt :: xs := ts | return (([],env),ts)
    guard (env.safe name)
    let (d,.semi :: tail) ← declaration name xs | none
    let ((ds,scope),rest) ← declarations (env.bind name false) n tail
    return ((d :: ds,scope),rest)

/-- A transfer is supported only for the same visible name as the
later member invocation. The execution still checks the receiver. -/
def transfer (env : Scope) : Reader (Option (Target × String)) := fun ts => do
  let some (dest,.dot :: .word key :: .gt :: .word "String" :: .dot ::
    .word "prototype" :: .dot :: .word source :: .semi :: tail) :=
    StringCalls.Parser.target env ts | return (none,ts)
  guard (key = source)
  return (some (dest,key),tail)

def current (env : Scope) : Reader Input := fun ts => do
  if let .word name :: xs := ts then
    if env.values.contains name then return (.plain (.name name),xs)
  let (v,rest) ← StringCalls.Parser.input {} ts
  match v with
  | .plain (.simple _) | .string _ (.simple _) | .list _ | .immediate _ | .discarded _
  | .different _ _ | .increment _ _ => return (v,rest)
  | _ => none

def arguments (env : Scope) : Nat → Reader (List Input)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp :: tail := ts then return ([],tail)
    let (x,tail) ← current env ts
    match tail with
    | .rp :: xs => return ([x],xs)
    | .comma :: xs =>
      let (ys,rest) ← arguments env n xs
      return (x :: ys,rest)
    | _ => none

def invoke (env : Scope) : Reader (String × Call) := fun ts => do
  let (base,.dot :: .word key :: .lp :: xs) ← StringCalls.Parser.receiver env ts | none
  match base with
  | .plain (.simple _) | .plain (.name _) | .string _ (.simple _) | .list _ => pure ()
  | _ => none
  let (args,rest) ← arguments env xs.length xs
  return ((key,⟨base,args⟩),rest)

end JsProof.Test262.StringCoercion.Parser
