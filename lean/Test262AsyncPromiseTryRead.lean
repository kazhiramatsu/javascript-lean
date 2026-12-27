import Test262AsyncPromiseTryLex

/-!
The helper capability for compareArray.js is exact. asyncHelpers.js is always required. Both the callback and every observer must be present and consume all tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (take)

def readArguments : Reader File := fun ts => do
  let ts ← take [.word "assert",.dot,.word "compareArray",.lp,.word "Array",.dot,
    .word "prototype",.dot,.word "slice",.dot,.word "call",.lp,.word "arguments",
    .rp,.comma,.lb] ts
  let (expected,ts) ← items .rb 25 ts
  let ts ← endBody (← take [.rp] ts)
  let (args,ts) ← items .rp 25 (← take [.comma] ts)
  return (⟨.base,args,.arguments expected,.direct⟩,← endBlock ts)

def readReturn : Reader File := fun ts => do
  let ts ← take [.word "var",.word "sentinel",.eq,.lc,.word "sentinel",.colon,
    .word "true",.rc,.semi] ts
  let ts ← openTry .base (← asyncBlock ts)
  if let ⟨.word "assert",_⟩ :: _ := ts then return ← readArguments ts
  let (body,ts) ← readExit .sentinel ts
  let ts ← take [.rp,.dot,.word "then",.lp,.word "function",.lp,.word "v",.rp,.lc] ts
  let (x,ts) ← readSame .sentinel "v" ts
  return (⟨.base,[],body,.same x⟩,← endBlock (← take [.rc,.rp] ts))

def readCaught : Reader File := fun ts => do
  let ts ← take [.word "var",.word "error",.eq,.lc,.rc,.semi,.word "var",
    .word "instance",.eq] (← subclass ts)
  let (body,ts) ← readExit .error (← openTry .sub ts)
  let (instanceOf,ts) ← owner (← take [.rp,.semi,.word "assert",.lp,.word "instance",
    .word "instanceof"] ts)
  let ts ← asyncBlock (← take [.rp,.semi] ts)
  let ts ← afterThrow (← take [.word "instance",.dot,.word "then",.lp,
    .word "function",.lp,.rp,.lc] ts)
  let ⟨.str _,_⟩ :: ts ← take [.word "new",.word "Test262Error",.lp] ts | none
  let ts ← take [.rp,.semi,.rc,.comma,.word "function",.lp,.word "observedError",.rp,.lc] ts
  let (x,ts) ← readSame .error "observedError" ts
  return (⟨.sub,[],body,.caught instanceOf x⟩,← endBlock (← take [.rc,.rp] ts))

def readThrows : Reader File := fun ts => do
  let ts ← take [.word "assert",.dot,.word "throwsAsync",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc] (← asyncBlock ts)
  let (body,ts) ← readExit .none (← openTry .base (← afterReturn ts))
  let ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts ← endBody (← take [.rp] ts) | none
  return (⟨.base,[],body,.throws⟩,← endBlock (← take [.rp] ts))

def readFile : Reader File
  | ts@(⟨.word "class",_⟩ :: _) => readCaught ts
  | ts@(⟨.word "var",_⟩ :: _) => readReturn ts
  | ts => readThrows ts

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

end JsProof.Test262.AsyncPromiseTry
