import Test262ForOfResizeSyntax

/-!
Only a whole Script is recognized. A local view has to be used by
its own check and cannot redeclare an earlier binding. The two source
forms share a reader but cannot mix shared buffers and resizing calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)

/-- A generated list is scoped by a block containing exactly one check.
An exception check cannot silently swallow a failed array comparison. -/
def observe (each : Bool) (name : String) (ts : Tokens) :
    Option (Option Change × Option (List Nat) × Tokens) := do
  let (generated,ts) := match expected ts with
    | some (xs,ts) => (some xs,ts)
    | none => (none,ts)
  let (error,ts) ← match take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
      .comma,.lp,.rp] ts with
    | none => some (false,ts)
    | some ts => do
      guard (each && generated.isNone)
      pure (true,← take [.arrow,.lc] (← tight ts))
  let ts ← if each then
      take [.word "TestIterationAndResize",.lp,.word name,.comma] ts
    else take [.word "assert",.dot,.word "compareArray",.lp,.word "CollectValues",.lp,
      .word name,.rp,.comma] ts
  let (xs,ts) ← match generated with
    | some xs => do pure (some xs,← take [.word "expected"] ts)
    | none =>
      if error then do pure (none,← take [.word "null"] ts)
      else do
        let (xs,ts) ← literal ts
        pure (some xs,ts)
  let (req,ts) ← if each then do
      let (n,ts) ← timing (← take [.comma,.word "rab",.comma] ts)
      let (size,ts) ← extent (← take [.comma] ts)
      pure (some (Change.mk n size),ts)
    else some (none,ts)
  let ts ← take [.rp,.semi] ts
  let ts ← if error then take [.rc,.rp,.semi] ts else some ts
  let ts ← if generated.isSome then take [.rc] ts else some ts
  pure (req,xs,ts)

def scenarios (each : Bool) : Nat → List String → Tokens → Option Program
  | _,_,[⟨.rc,_⟩] => some []
  | 0,_,_ => none
  | n+1,seen,ts => do
    let ts ← if each then reset seen.isEmpty ts else some ts
    let (name,start,fixed,ts) ← view ts
    guard (!seen.contains name)
    let (req,xs,ts) ← observe each name ts
    let rest ← scenarios each n (name :: seen) ts
    pure (⟨start,fixed,req,xs⟩ :: rest)

def parse (ts : Tokens) : Option Program := do
  let (each,ts) ← prelude ts
  scenarios each names.length [] ts

end JsProof.Test262.ForOf.Resize
