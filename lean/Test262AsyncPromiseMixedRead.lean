import Test262AsyncPromiseMixedReadSeed

/-!
A list of declarations must be consumed exactly once in declaration order. The joined-error assertion must refer to the same rejections array that was furnished to Promise.any. The supplied helper capability is exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (take message)

def readHelper : Reader Watch := fun ts => do
  let ts ← take [.word "function",.lp,.word "settled",.rp,.lc,
    .word "checkSettledPromises",.lp,.word "settled",.comma,.lb] ts
  let (specs,ts) ← AsyncPromiseInputs.specs 25 {} ts
  return (.records specs,← take [.rc,.rp] (← message ts))

def readSame (ts : Tokens) : Option (Watch × Tokens) := do
  let (name,ts) ←
    if let some rest := take [.word "winner"] ts then some ("winner",rest)
    else (take [.lp,.word "resolution",.rp] ts).map (fun t => ("resolution",t))
  let (x,ts) ← literal (← same [.word name] (← arrow [.lc] ts))
  return (.same x,← take [.rc,.rp] (← message ts))

def readJoined : Reader Watch := fun ts => do
  let ⟨.str msg,_⟩ :: ts ← arrow [.word "$DONE",.lp] (← take [.lp,.rp] ts) | none
  let ts ← arrow [.lc] (← take [.rp,.comma,.word "error"] ts)
  let ts ← same [.word "error",.dot,.word "errors",.dot,.word "length"] ts
  let ts ← message (← take [.word "rejections",.dot,.word "length"] ts)
  let ⟨.str expected,_⟩ :: ts ← same [.word "error",.dot,.word "errors",.dot,
    .word "join",.lp,.str [],.rp] ts | none
  return (.joined msg expected,← take [.rc,.rp] (← message ts))

def readGroup : Reader File := fun ts => do
  let ((vs,xs),ts) ← declarations 25 [] ts
  guard (!vs.isEmpty)
  let (method,ts) ← op (← take [.word "Promise",.dot] ts)
  let ts ← take ([.lp,.lb] ++ xs ++ [.rb,.rp,.dot,.word "then",.lp]) ts
  let (w,rest) ← match method with
    | .allSettled => readHelper ts
    | .any | .race => readSame ts
    | _ => none
  return (⟨vs,method,w⟩,← host rest)

def readArray (name : String) : Reader File := fun ts => do
  let (vs,ts) ← values 25 ts
  guard (!vs.isEmpty)
  let ts ← take [.semi,.word "Promise",.dot,.word "any",.lp,.word name,.rp,
    .dot,.word "then",.lp] ts
  let (w,ts) ← if name == "rejections" then readJoined ts else readSame ts
  return (⟨vs,.any,w⟩,← host ts)

def readFile : Reader File := fun ts => do
  if let some tail := take [.word "let",.word "rejections",.eq,.lb] ts then
    return ← readArray "rejections" tail
  if let some tail := take [.word "let",.word "fulfillables",.eq,.lb] ts then
    return ← readArray "fulfillables" tail
  readGroup ts

def parse (helpers : Bool) (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  guard (f.helper == helpers)
  return f

theorem parse_iff {helpers : Bool} {ts : Tokens} {f : File} :
    parse helpers ts = some f ↔ readFile ts = some (f,[]) ∧ f.helper = helpers := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil =>
      obtain ⟨checked,ok⟩ := AsyncPromiseIter.guardSome ok
      cases ok
      exact ⟨read,beq_iff_eq.mp checked⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    change (guard (f.helper == f.helper) >>= fun _ => some f) = some f
    cases f.helper <;> rfl

end JsProof.Test262.AsyncPromiseMixed
