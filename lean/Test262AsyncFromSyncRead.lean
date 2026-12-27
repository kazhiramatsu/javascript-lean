import Test262AsyncFromSyncAssertions
import Test262AsyncFromSyncCheck

/-!
The async and synchronous scripts use different harness contracts.
A completion-producing callback is mandatory for the async profile.
No user-defined global names or assertion properties are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
def declareVal (ts : Tokens) : Option (Option Payload × Tokens) := do
  match take [.word "var",.word "val",.eq] ts with
  | none => pure (none,ts)
  | some ts =>
    let (v,ts) ← textToken ts
    pure (some (.text v),← finish ts)

def readRequest (hasError : Bool) (val : Option Payload) (ts : Tokens) :
    Option (Request × Tokens) := do
  let ⟨.word word,_⟩ :: ts ← take [.word "iter",.dot] ts | none
  let op ← match word with
    | "throw" => some Op.raise
    | "return" => some Op.leave
    | _ => none
  let ts ← take [.lp] ts
  match take [.rp] ts with
  | some ts => pure (⟨op,none⟩,ts)
  | none =>
    let (v,ts) ← match take [.word "thrownError"] ts with
      | some ts => do
        guard hasError
        pure (.saved,ts)
      | none => bindingValue val ts
    pure (⟨op,some v⟩,← take [.rp] ts)

def readNested (hasError : Bool) (ts : Tokens) : Option (Use × Tokens) := do
  let ⟨.word k,_⟩ :: ts := ts | none
  guard (k == "var" || k == "let")
  let ts ← finish (← take [.word "iter",.eq,.word "asyncg",.lp,.rp] ts)
  let (val,ts) ← declareVal ts
  let ts ← take ([.word "iter",.dot,.word "next",.lp,.rp] ++ activeThen) ts
  let (q,ts) ← readRequest hasError val ts
  let (expect,ts) ← readHandler hasError val true ts
  let ts ← rescueTail ts
  let ts ← rescueTail (← take [.rc,.rp] ts)
  pure (.nested q expect,ts)

def readClient (hasError : Bool) (ts : Tokens) : Option (Use × Tokens) := do
  match take [.word "var",.word "result",.eq] ts with
  | some ts =>
    let ts ← finish (← take [.word "asyncg",.lp,.rp,.dot,.word "next",.lp,.rp] ts)
    let ts ← take [.word "assert",.lp,.word "result",.word "instanceof",.word "Promise"] ts
    pure (.promise,← assertionEnd [] ts)
  | none =>
    match take [.word "asyncg",.lp,.rp,.dot,.word "next",.lp,.rp] ts with
    | some ts =>
      let (expect,ts) ← readHandler hasError none false ts
      pure (.single expect,← notifyTail ts)
    | none => readNested hasError ts

def parse (ts : Tokens) : Option Program := do
  let (hasError,ts) ← errorDeclaration ts
  let (g,ts) ← readSource hasError ts
  let (use,[]) ← readClient hasError ts | none
  pure ⟨g,use⟩

def checkFor (asyncFlag : Bool) (p : Program) : Bool :=
  decide (p.asynchronous = asyncFlag) && p.check

theorem mode {asyncFlag : Bool} {p : Program} (h : checkFor asyncFlag p = true) :
    p.asynchronous = asyncFlag ∧ p.Pass := by
  rw [checkFor,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,Program.sound h.2⟩

end JsProof.Test262.AsyncFromSync
