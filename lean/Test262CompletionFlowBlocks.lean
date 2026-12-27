import Test262CompletionFlowHeader

/-!
The reader validates abrupt targets even on untaken paths. Static
labels and switch or loop nesting are tracked separately. Clauses stop
at a following case, default, or closing brace. A second default and
a try statement without either a matching catch or finally are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open AsyncFromSync (take tight finish)

def endList : Tokens → Bool
  | [] | ⟨.rc,_⟩ :: _ | ⟨.word "case",_⟩ :: _ | ⟨.word "default",_⟩ :: _ => true
  | _ => false

def statements (inner : Parser) (ctx : Context) : Nat → Reader (List Statement)
  | 0,ts => if endList ts then some ([],ts) else none
  | n+1,ts => do
    if endList ts then pure ([],ts)
    else
      let (x,ts) ← inner ctx ts
      let (xs,ts) ← statements inner ctx n ts
      pure (x :: xs,ts)

def block (inner : Parser) (ctx : Context) (ts : Tokens) : Option (Statement × Tokens) := do
  let ts ← take [.lc] ts
  let (xs,ts) ← statements inner ctx ts.length ts
  return (.block xs,← take [.rc] ts)

def clauseHead (seenDefault : Bool) : Reader (Option Scalar)
  | ⟨.word "default",_⟩ :: ⟨.colon,_⟩ :: ts => do
    guard (!seenDefault)
    return (none,ts)
  | ⟨.word "case",_⟩ :: ts => do
    let (v,ts) ← literal ts
    return (some v,← take [.colon] ts)
  | _ => none

def clauses (inner : Parser) (ctx : Context) :
    Nat → Bool → Reader (List (Clause Statement))
  | _,_,⟨.rc,_⟩ :: ts => some ([],ts)
  | 0,_,_ => none
  | n+1,seen,ts => do
    let (test,ts) ← clauseHead seen ts
    let (items,ts) ← statements inner ctx ts.length ts
    let (cs,ts) ← clauses inner ctx n (seen || test.isNone) ts
    return ((test,.block items) :: cs,ts)

def switchBlock (inner : Parser) (ctx : Context) (ts : Tokens) :
    Option (Statement × Tokens) := do
  let (v,ts) ← literal (← take [.lp] ts)
  let ts ← take [.rp,.lc] ts
  let (items,ts) ← clauses inner {ctx with inCase := true} ts.length false ts
  return (.switchOn v items,ts)

def catchBlock (inner : Parser) (ctx : Context) :
    Reader (Option Statement)
  | ⟨.word "catch",_⟩ :: ⟨.lp,_⟩ :: ⟨.word name,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard ((name = "err" ∨ name = "e") ∧ ctx.names.contains name = false)
    let (body,us) ← block inner ctx ts
    return (some body,us)
  | ts => some (none,ts)

def attempt (inner : Parser) (ctx : Context) (ts : Tokens) :
    Option (Statement × Tokens) := do
  let (body,ts) ← block inner ctx ts
  let (handler,ts) ← catchBlock inner ctx ts
  match take [.word "finally"] ts with
  | some tail =>
    let (final,us) ← block inner ctx tail
    pure (.attempt body handler (some final),us)
  | none =>
    guard handler.isSome
    pure (.attempt body handler none,ts)

def branchBody (inner : Parser) (ctx : Context) (ts : Tokens) :
    Option (Statement × Tokens) := do
  let (c,ts) ← condition ctx (← take [.lp] ts)
  let (yes,ts) ← inner ctx (← take [.rp] ts)
  match take [.word "else"] ts with
  | some more =>
    let (no,us) ← inner ctx more
    pure (.choose c yes no,us)
  | none => pure (.choose c yes .blank,ts)

def once (inner : Parser) (ctx : Context) (labels : List String) (ts : Tokens) :
    Option (Statement × Tokens) := do
  let (body,ts) ← inner {ctx with inLoop := true} ts
  let ts ← take [.word "while",.lp,.word "false",.rp] ts
  return (.once labels body,← finish ts)

def jump (ctx : Context) (leave : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let target := if leave then Exit.stop else Exit.next
  match ts with
  | ⟨.word name,false⟩ :: us =>
    guard (if leave then ctx.labels.contains name else ctx.looping.contains name)
    pure (.jump (target (some name)),← finish us)
  | _ =>
    guard (ctx.inLoop || (leave && ctx.inCase))
    pure (.jump (target none),← finish ts)

end JsProof.Test262.Completions.Flow
