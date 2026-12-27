import Test262StringSplitProbeRun
import Test262StringSplitRead
import Test262StringCallsRead

/-! The sole optional receiver binding must precede all uses. A conversion
of an object initializer can be inlined only at its single adjacent use,
with no intervening write. A reference array captures a primitive string.
Subsequent calls require reuse of the same bound receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringSplitProbe.Parser
open TypedArrayBrands (Reader Tokens)
open StringSplit.Parser (Scope)
open StringCalls (Input)
open StringScripts (Argument)

def expression : Input → Option Expr
  | .plain (.simple (.atom (.datum v))) => some (.literal v)
  | .immediate d => some (.immediate d)
  | .different x y => some (.different x y)
  | .discarded d => some (.discard d)
  | _ => none

def args (ts : Tokens) : Option (List Expr × Tokens) := do
  let (xs,.semi :: tail) ← StringCalls.Parser.params {} ts.length ts | none
  return (← xs.mapM expression,tail)

def admissible : Input → Bool
  | .plain (.simple (.atom (.datum (.text _))))
  | .plain (.simple (.boxed (.datum _)))
  | .string _ (.simple (.atom (.datum _))) => true
  | _ => false

def bound (ts : Tokens) : Option (Scope × Tokens) := do
  let .word "var" :: .word name :: .gt :: xs := ts | none
  guard (Realm.scriptIdentifier name)
  let some (v,.semi :: tail) := StringCalls.Parser.input {} xs | return ({},ts)
  match v with
  | .plain (.object _) => pure ()
  | _ => guard (admissible v)
  return ({names := [name],bound := some (name,v)},tail)

def reference (env : Scope) : Reader Scope
  | .word "var" :: .word ref :: .gt :: .lb :: .word id :: .rb :: .semi :: xs => do
    let (name,.plain (.simple (.atom (.datum (.text s))))) ← env.bound | none
    guard (env.safe ref && id == name)
    return ({env with names := ref :: env.names,reference := some (ref,[s])},xs)
  | xs => some (env,xs)

def direct (src : Argument) (name : String) : Reader Input
  | .word "String" :: .lp :: .word used :: .rp :: rest => do
    guard (used = name)
    return (.string false src,rest)
  | .word "new" :: .word "String" :: .lp :: .word used :: .rp :: rest => do
    guard (used = name)
    return (.string true src,rest)
  | _ => none

def subject (env : Scope) (target : StringSplit.Target) (ts : Tokens) :
    Option (Input × Tokens) := do
  match env.bound with
  | none =>
    guard (target = .direct)
    let (v,rest) ← StringCalls.Parser.input {} ts
    let .immediate _ := v | none
    return (v,rest)
  | some (name,.plain (.object entries)) =>
    guard (target = .direct)
    direct (.object entries) name ts
  | some (name,v) =>
    let .word id :: rest := ts | none
    guard (id = name)
    return (v,rest)

def invoke : Reader (List Expr)
  | .dot :: .word "split" :: .lp :: xs => args xs
  | _ => none

end JsProof.Test262.StringSplitProbe.Parser
