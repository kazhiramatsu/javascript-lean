import Test262AsyncPromiseOrderSyntax

/-!
Read the branch itself, including inline returns. The sole ASI case
is a checkSequence call immediately before a right brace. The handler
grammar has no free user references other than the one declared sequence.
The eventual profile switch is checked against actual compareArray use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (take variableId formals Scope)
open AsyncPromiseIter (number quoted noBreak)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
def lexAll := PromiseMethod.lexAll

def scalar : Reader Values.Datum := fun ts => do
  let (.literal v,ts) ← PromiseMethod.literal ts | none
  return (v,ts)

def arrayBody (read : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,ts => do
    if let some tail := take [.rb] ts then return ([],tail)
    let (x,ts) ← read ts
    if let some tail := take [.rb] ts then return ([x],tail)
    let (xs,ts) ← arrayBody read n (← take [.comma] ts)
    return (x::xs,ts)

def sequencePush : Reader Nat := fun ts => do
  let ts ← take [.word "sequence",.dot,.word "push",.lp] ts
  let (n,ts) ← number ts
  return (n,← take [.rp,.semi] ts)

def sequenceCheck : Tokens → Option Tokens := fun ts => do
  let ts ← take [.word "checkSequence",.lp,.word "sequence"] ts
  let ts := match ts with
    | ⟨.comma,_⟩::⟨.str _,_⟩::rest => rest
    | _ => ts
  let ts ← take [.rp] ts
  if let some tail := take [.semi] ts then return tail
  guard (take [.rc] ts).isSome
  return ts

inductive Style where
  | block | expression
  deriving Repr

def closure : Reader (List String × Style) := fun ts => do
  if let some args := take [.word "function",.lp] ts then
    let (names,rest) ← formals args
    return ((names,.block),← take [.lc] rest)
  let (names,ts) ← if let some args := take [.lp] ts then formals args else do
    let (x,ts) ← variableId ts
    pure ([x],ts)
  let ts ← take [.arrow] (← noBreak ts)
  if let some rest := take [.lc] ts then return ((names,.block),rest)
  return ((names,.expression),ts)

def argument (args : List String) (ts : Tokens) : Option Tokens := do
  let [x] := args | none
  take [.word x] ts

def same (args : List String) : Reader Test := fun ts => do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  if let some tail := take [.word "sequence",.dot,.word "length",.comma] ts then
    let (n,rest) ← number tail
    return (.length n,← PromiseMethod.message rest)
  let ts ← argument args ts
  if let some tail := take [.dot,.word "errors"] ts then
    if let some rest := take [.dot,.word "length",.comma] tail then
      let (n,rest) ← number rest
      return (.errors n,← PromiseMethod.message rest)
    let (i,rest) ← number (← take [.lb] tail)
    let (v,rest) ← scalar (← take [.rb,.comma] rest)
    return (.reason i v,← PromiseMethod.message rest)
  let (v,ts) ← scalar (← take [.comma] ts)
  return (.same v,← PromiseMethod.message ts)

def assertion (args : List String) : Reader Test := fun ts => do
  if let some rest := take [.word "assert",.lp] ts then
    let rest ← take [.word "instanceof",.word "AggregateError"] (← argument args rest)
    return (.aggregate,← PromiseMethod.message rest)
  if let some rest := take [.word "assert",.dot,.word "compareArray",.lp] ts then
    let rest ← take [.comma,.lb] (← argument args rest)
    let (xs,rest) ← arrayBody scalar 9 rest
    return (.compare xs,← PromiseMethod.message rest)
  same args ts

def commands (args : List String) : Nat → Reader (List Command)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [.rc] ts then return ([],rest)
    if let some rest := take [.word "return"] ts then
      let rest ← sequenceCheck (← noBreak rest)
      return ([.returnSequence],← take [.rc] rest)
    if let some rest := take [.word "throw"] ts then
      let rest ← take [.word "new",.word "Test262Error",.lp] (← noBreak rest)
      let (_,rest) ← quoted rest
      return ([.fail],← take [.rp,.semi,.rc] rest)
    let (a,ts) ← if let some (i,t) := sequencePush ts then pure (Command.push i,t)
      else if let some t := sequenceCheck ts then pure (Command.assert .sequence,t)
      else do
        let (test,rest) ← assertion args ts
        pure (Command.assert test,rest)
    let (xs,ts) ← commands args n ts
    return (a::xs,ts)

def handler (s : Scope) : Reader Handler := fun ts => do
  if let some rest := take [.word "$DONE"] ts then return (.done,rest)
  guard s.sequence
  let ((args,.block),ts) ← closure ts | none
  guard (args.isEmpty || args == ["result"] || args == ["resolved"] || args == ["outcome"])
  let (body,ts) ← commands args 13 ts
  return (.code body,ts)

def link (s : Scope) : Reader Link := fun ts => do
  if let some rest := take [.dot,.word "catch",.lp] ts then
    let (err,rest) ← handler s rest
    return (⟨.absent,err⟩,← take [.rp] rest)
  let (ok,ts) ← handler s (← take [.dot,.word "then",.lp] ts)
  if let some rest := take [.rp] ts then return (⟨ok,.absent⟩,rest)
  let (err,ts) ← handler s (← take [.comma] ts)
  return (⟨ok,err⟩,← take [.rp] ts)

def links (s : Scope) : Nat → Reader (List Link)
  | 0,_ => none
  | n+1,ts => do
    if (take [.dot] ts).isNone then return ([],ts)
    let (l,ts) ← link s ts
    let (ls,ts) ← links s n ts
    return (l::ls,ts)

end JsProof.Test262.AsyncPromiseOrder
