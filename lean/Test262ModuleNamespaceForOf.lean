import Test262ModuleNamespaceArrays

/-!
Read each array element and each assertion, including optional message expressions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal)

def definedAt (binder : String) (ts : Tokens) : Option ((Path × Bool × Change) × Tokens) := do
  let (.apply (.define throwing c) p (.variable x),rest) ← basic ts | none
  guard (x == binder && p.root != binder)
  return ((p,throwing,c),rest)

def iteration (binder : String) : Reader Iteration
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let ((p,throwing,c),⟨.comma,_⟩ :: more) ← definedAt binder ts | none
    if let some (d,tail) := literal more then
      return (.define p throwing c (.completion d),← closeWith binder tail)
    let (other,tail) ← binding more
    guard (other != binder)
    return (.define p throwing c (.identity other),← closeWith binder tail)
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: ⟨.lp,_⟩ ::
      ⟨.word ex,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (ex == "TypeError" || ex == "ReferenceError")
    let e ← Runtime.errorName ex
    let ((p,throwing,c),⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← definedAt binder ts | none
    return (.define p throwing c (.raised e),← closeWith binder rest)
  | _ => none

-- A block-local snapshot is created afresh on every iteration and
-- is observed only through its writable bit in that same block.
def writable (binder : String) (ts : Tokens) : Option (Iteration × Tokens) := do
  let (d,⟨.eq,_⟩ :: expr) ← binding ts | none
  let (.apply .descriptor p (.variable k),⟨.semi,_⟩ ::
      ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.word v,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "writable",_⟩ ::
      ⟨.comma,_⟩ :: expect) ← basic expr | none
  guard (k == binder && d == v && d != binder && unshadowed d &&
    p.root != binder && p.root != d)
  let (.flag b,tail) ← literal expect | none
  return (.writable p b,← closeWith binder tail)

def iterations (binder : String) : Nat → Reader (List Iteration)
  | _,⟨.rc,_⟩ :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (a,rest) ← iteration binder ts
    let (more,tail) ← iterations binder n rest
    return (a::more,tail)

def loopBody (binder : String) : Reader (List Iteration)
  | ⟨.word "const",_⟩ :: ts => do
    let (a,⟨.rc,_⟩ :: tail) ← writable binder ts | none
    return ([a],tail)
  | ts => iterations binder ts.length ts

def forLoop : Reader Action
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "const",_⟩ :: ts => do
    let (k,⟨.word "of",_⟩ :: rest) ← binding ts | none
    guard (unshadowed k)
    let (items,⟨.rp,_⟩ :: ⟨.lc,_⟩ :: body) ← seqExpr k rest | none
    let (ops,tail) ← loopBody k body
    guard (!ops.isEmpty)
    return (.forKeys items ops,tail)
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "let",_⟩ :: ts => repeatLoop ts
  | _ => none

end Parse

end JsProof.Test262.ModuleNamespace
