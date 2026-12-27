import Test262PromiseTrySyntax

/-!
Admit a closed sequence of invalid-receiver observations or one successful construction. The contiguous += token, fixed forwarding of the executor, visible assignments and complete observations are all required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open PromiseMethod (take message)
open JsProof.Test262.Runtime (Lexeme)
open AsyncPromiseTry (Family owner afterThrow)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

def readKind : Reader ExceptionKind
  | ⟨.word "TypeError",_⟩ :: ts => some (.typeError,ts)
  | ⟨.word "Test262Error",_⟩ :: ts => some (.testError,ts)
  | _ => none

def readReceiver : Reader Attempt
  | ⟨.word "eval",_⟩ :: ts => some (.indirectEval,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.primitive .symbol,ts)
  | ts => do
    let (.literal v,ts) ← PromiseMethod.literal ts | none
    return (.primitive (.scalar v),ts)

def badCall (custom : Bool) : Reader Probe := fun ts => do
  let (expected,ts) ← readKind (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let ts ← take [.comma,.word "function",.lp,.rp,.lc,.word "Promise",.dot,
    .word "try",.dot,.word "call",.lp] ts
  let (target,ts) ←
    if custom then
      (take [.word "CustomPromise",.comma,.word "function",.lp,.rp,.lc,.rc] ts).map
        (fun rest => (Attempt.throwing,rest))
    else readReceiver ts
  return (⟨target,expected⟩,← message (← take [.rp,.semi,.rc] ts))

def badCalls : Nat → Reader (List Probe)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,ts => do
    let (p,tail) ← badCall false ts
    let (more,rest) ← badCalls n tail
    return (p::more,rest)

def custom : Reader File := fun ts => do
  let ts ← afterThrow (← take [.word "var",.word "CustomPromise",.eq,.word "function",
    .lp,.rp,.lc] ts)
  let (p,ts) ← badCall true (← take [.word "new",.word "Test262Error",.lp,
    .rp,.semi,.rc,.semi] ts)
  return (.invalid [p],ts)

def same (lhs : List Lexeme) : Tokens → Option Tokens :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma])

def family (sub : Bool) : Reader Family := fun ts => do
  let (k,ts) ← owner ts
  guard (sub || decide (k = .base))
  return (k,ts)

def inspectInstance (sub : Bool) : Reader Inspect := fun ts => do
  let ts ← take [.word "function",.lp,.rp,.lc,.rc,.rp,.semi] ts
  let (k,ts) ← family sub (← same [.word "instance",.dot,.word "constructor"] ts)
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "instance",
    .word "instanceof"] (← message ts)
  let (target,ts) ← family sub ts
  let ⟨.word b,_⟩ :: tail ← take [.comma] ts | none
  guard (b == "true" || b == "false")
  return (⟨k,target,b == "true"⟩,← message tail)

def readInit : Tokens → Option Tokens :=
  take [.word "var",.word "instance",.eq,.word "Promise",.dot,.word "try"]

def direct : Reader File := fun ts => do
  let (p,ts) ← inspectInstance false (← take [.lp] (← readInit ts))
  return (.direct p,ts)

def counted : Reader File := fun ts => do
  let ts ← take [.word "var",.word "executor",.eq,.word "null",.semi,
    .word "var",.word "callCount",.eq,.number 0,.semi,
    .word "class",.word "SubPromise",.word "extends",.word "Promise",.lc,
    .word "constructor",.lp,.word "a",.rp,.lc,.word "super",.lp,.word "a",.rp,.semi,
    .word "executor",.eq,.word "a",.semi,.word "callCount",.addEq,.number 1,
    .semi,.rc,.rc] ts
  let (p,ts) ← inspectInstance true (← take [.dot,.word "call",.lp,
    .word "SubPromise",.comma] (← readInit ts))
  let ⟨.number n,_⟩ :: ts ← same [.word "callCount"] ts | none
  let ⟨.str kind,_⟩ :: ts ← same [.word "typeof",.word "executor"] (← message ts) | none
  return (.counted p ⟨n,kind⟩,← message ts)

def readFile : Reader File
  | ts@(⟨.word "var",_⟩ :: ⟨.word "instance",_⟩ :: _) => direct ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "executor",_⟩ :: _) => counted ts
  | ts@(⟨.word "assert",_⟩ :: _) => do
    let (ps,tail) ← badCalls 25 ts
    return (.invalid ps,tail)
  | ts => custom ts

def parse (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  return f

theorem parse_iff {ts : Tokens} {f : File} :
    parse ts = some f ↔ readFile ts = some (f,[]) := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil => cases ok; exact read
  · intro read
    rw [read]
    rfl

end JsProof.Test262.PromiseTry
