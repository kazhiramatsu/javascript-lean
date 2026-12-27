import Test262AsyncRejectSyntax
import Test262AsyncDelegateRead

/- All 12 wrapper forms preserve the parsed body. An inline rejection
   handler may include a third already-evaluated $DONE argument. The
   built-in then consumes its first two arguments only. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Form Expected privateGetter privateChecks statementEnd iter arrow
                    message reportTail asserted assertAt numberCheck afterCount raiseTest)
open Destructuring.Read (take)

variable {α : Type}

def classBody (readBody : Reader α) (ts : Tokens) : Option (α × Form × Tokens) := do
  let assignment := take [.word "var",.word "C",.eq] ts
  let ts ← if let some ts := assignment then take [.word "class",.lc] ts
    else take [.word "class",.word "C",.lc] ts
  let stat := take [.word "static"] ts
  let ⟨.star,false⟩ :: ⟨.word name,_⟩ :: ts ← take [.word "async"] (stat.getD ts) | none
  guard (name = "#gen" ∨ name = "gen")
  let hidden := name == "#gen"
  let (value,ts) ← readBody ts
  let ts ← if hidden then privateGetter stat.isSome ts else some ts
  let ts ← take [.rc] ts
  let ts ← if assignment.isSome then statementEnd ts else some ts
  let form := Form.classMethod assignment.isSome stat.isSome hidden
  if hidden then return (value,form,← privateChecks stat.isSome ts)
  let ts ← take [.word "var",.word "gen",.eq,.word "C",.dot] ts
  let ts ← if stat.isSome then some ts else take [.word "prototype",.dot] ts
  return (value,form,← take [.word "gen",.semi] ts)

def expression (readBody : Reader α) : Tokens → Option (α × Form × Tokens)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => do
    let named := take [.word "g"] ts
    let (value,ts) ← readBody (named.getD ts)
    return (value,.expression named.isSome,← take [.semi] ts)
  | ⟨.lc,_⟩ :: ⟨.word "async",_⟩ :: ⟨.star,false⟩ :: ⟨.word "method",_⟩ :: ts => do
    let (value,ts) ← readBody ts
    return (value,.object,← take [.rc,.dot,.word "method",.semi] ts)
  | _ => none

def wrapper (readBody : Reader α) : Tokens → Option (α × Form × Tokens)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ⟨.word "gen",_⟩ :: ts => do
    let (value,rest) ← readBody ts
    return (value,.declaration,rest)
  | ts => do
    if let some ts := take [.word "var",.word "gen",.eq] ts then return ← expression readBody ts
    classBody readBody ts

def second (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,
    .lp,.lc,.word "done",.comma,.word "value",.rc,.rp] ts
  let ts ← asserted "done" "true" (← take [.lc] (← arrow ts))
  reportTail (← asserted "value" "undefined" ts)

def handler (source : Source) (ts : Tokens) : Option (Expected × Tokens) := do
  let (arg,reason) := match source with
    | .expression => ("v","obj")
    | _ => ("rejectValue","error")
  let ts ← arrow (← take [.word arg] ts)
  let ts ← assertAt arg (← take [.lc] ts)
  let (expect,ts) ← if let some r := take [.dot,.word "constructor",.comma,.word "TypeError"] ts
    then some (Expected.typeError,r) else do
      pure (Expected.reason,← take [.comma,.word reason] ts)
  return (expect,← take [.rc] (← second (← message ts)))

def listeners (source : Source) (ts : Tokens) : Option (Listener × Expected × Tokens) := do
  let ts ← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,.lp,.rp] ts
  let ts ← raiseTest (← take [.lc] (← arrow ts))
  if let some rest := take [.rc,.rp,.dot,.word "catch",.lp] ts then
    let (expect,ts) ← handler source rest
    return (.separate,expect,← take [.rp,.semi] ts)
  let (expect,ts) ← handler source (← take [.rc,.comma] ts)
  let extra := take [.comma,.word "$DONE"] ts
  let ts ← take [.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] (extra.getD ts)
  return (.inlineThen extra.isSome,expect,ts)

def parse (ts : Tokens) : Option Program := do
  let (setup,ts) ← prelude ts
  let ts ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  let (source,form,ts) ← wrapper (body setup) ts
  let (listener,expected,ts) ← listeners source (← iter form ts)
  let (count,ts) ← numberCheck "callCount" ts
  let [] ← afterCount form ts | none
  return ⟨source,form,listener,expected,count⟩

end JsProof.Test262.AsyncReject
