import Test262DateStaticsRun
import Test262ArrayLengthRestoreRead

/-!
Only direct intrinsic probes and literal diagnostic messages.
No declarations, computed receivers or additional method arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateStatics
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open ArrayLengthRestore (natural same)
open EnumerateOwnFlag (text endAssert)

abbrev lexAll := ArrayLengthRestore.lexAll

def equality (ts : Tokens) : Option (Row × Tokens) := do
  if let some t := take [.word "typeof",.word "Date",.dot,.word "now",.lp,.rp,.comma] ts then
    let (s,t) ← text t
    return (.now s,← endAssert t)
  else
    let (n,t) ← natural (← take [.word "Date",.dot,.word "length",.comma] ts)
    return (.length n,← endAssert t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  if let some t := same ts then equality t
  else
    let t ← take [.word "assert",.lp] ts
    let (b,t) := match t with
      | ⟨.bang,_⟩::tail => (false,tail)
      | _ => (true,t)
    if let some t := take [.word "Date",.dot,.word "hasOwnProperty",.lp] t then
      let (s,t) ← text t
      guard (known s)
      return (.own s b,← endAssert (← take [.rp] t))
    else
      let t ← take [.word "Function",.dot,.word "prototype",.dot,.word "isPrototypeOf",
        .lp,.word "Date",.rp] t
      return (.parent b,← endAssert t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    return r::(← rows n t)

def parse (ts : Tokens) : Option Program := do
  let p ← rows 10 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateStatics
