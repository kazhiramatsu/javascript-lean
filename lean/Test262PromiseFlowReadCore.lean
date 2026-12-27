import Test262PromiseFlowLex

/-!
The closed binding names are selected by each client. Counters are read only if declared, and every assertion operand is parsed from source. Newlines in throw and return positions are checked after comment scanning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow.Read
open Values
open PromiseMethod (take sameLine message)

def text (v : String) : Text := (JsProof.bytes v).map Char.toNat

def ret (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  guard (sameLine t)
  return t

def raising (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  guard (sameLine t)
  return t

def form (ts : Tokens) : Option Tokens := do
  let t := (take [.colon,.word "function"] ts).getD ts
  take [.lp,.rp,.lc] t

def methodName (name : String) : Option Comb :=
  match name with
  | "all" => some .all
  | "allSettled" => some .allSettled
  | "any" => some .any
  | "race" => some .race
  | _ => none

def method (target : Option String) : Reader Comb := fun ts => do
  let ⟨.word name,_⟩ :: t ← take [.word "Promise",.dot] ts | none
  let op ← methodName name
  if let some owner := target then
    return (op,← take [.dot,.word "call",.lp,.word owner,.comma] t)
  return (op,← take [.lp] t)

def key (name : String) : Option Counter :=
  match name with
  | "nextCount" => some .next
  | "returnCount" => some .returns
  | "callCount" => some .calls
  | "getCount" => some .gets
  | "originalCallCount" => some .old
  | "newCallCount" => some .replacement
  | "rejectCallCount" => some .reject
  | _ => none

def countDecl (name : String) (ts : Tokens) :=
  take [.word "var",.word name,.eq,.number 0,.semi] ts

def increment (name : String) (ts : Tokens) :=
  take [.word name,.addEq,.number 1,.semi] ts

def assertSame (ts : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp] ts

def checks (allowed : List Counter) : Nat → Tokens → Option (List Test)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: ⟨.number count,_⟩ :: t ← assertSame ts | none
    let field ← key name
    guard (allowed.contains field)
    return .count field count :: (← checks allowed n (← message t))

def finish (op : Comb) (x : Input) (allowed : List Counter) (ts : Tokens) : Option File := do
  let tests ← checks allowed 9 (← take [.rp,.semi] ts)
  guard (!tests.isEmpty)
  return ⟨op,[x],tests⟩

def freshError : Reader Cause := fun ts => do
  let ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: t ← take [.word "new"] ts | none
  let e ← match name with
    | "Test262Error" => some Cause.testError
    | "Error" => some Cause.ordinary
    | _ => none
  let rest := match t with
    | ⟨.str _,_⟩ :: tail => tail
    | _ => t
  return (e,← take [.rp,.semi] rest)

def poison (ts : Tokens) : Option Tokens := do
  let (.testError,t) ← freshError (← raising ts) | none
  return t

def blank (name : String) (ts : Tokens) :=
  take [.word "var",.word name,.eq,.lc,.rc,.semi] ts

def pending (name : String) (ts : Tokens) :=
  take [.word "var",.word name,.eq,.word "new",.word "Promise",.lp,.word "function",
    .lp,.rp,.lc,.rc,.rp,.semi] ts

def define (owner name : String) (ts : Tokens) :=
  take [.word "Object",.dot,.word "defineProperty",.lp,.word owner,.comma,.str (text name),
    .comma,.lc] ts

def getter (ts : Tokens) := do
  form (← take [.word "get"] ts)

def endProperty (ts : Tokens) :=
  take [.rc,.rc,.rp,.semi] ts

end JsProof.Test262.PromiseFlow.Read
