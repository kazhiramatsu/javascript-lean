import Test262HarnessArrayAtom

/-!
Recognize the full diagnostic helper and the exact zero-formal wrapper
which receives a spread fixture. Only that wrapper can resolve the
arguments binding. A spread over an ordinary non-iterable is rejected.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def helperBody : List Lexeme :=
  [.lp,.word "func",.comma,.word "errorMessage",.rp,.lc,
   .word "var",.word "caught",.eq,.word "false",.semi,.word "try",.lc,
   .word "func",.lp,.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
   .word "caught",.eq,.word "true",.semi,
   .word "assert",.dot,.word "sameValue",.lp,.word "error",.dot,.word "constructor",
     .comma,.word "Test262Error",.rp,.semi,
   .word "assert",.dot,.word "sameValue",.lp,.word "error",.dot,.word "message",
     .comma,.word "errorMessage",.rp,.semi,.rc,
   .word "assert",.lp,.word "caught",.comma,.word "#caughtMessage",.rp,.semi,.rc]

def helper (ts : Tokens) : Option (String × Tokens) := do
  let ts ← take [.word "function"] ts
  let ⟨.word name,_⟩ :: ts := ts | none
  guard (decide (name = "checkFormatOfAssertionMessage" ∨ name = "assertThrows"))
  return (name,← take helperBody ts)

def fixture : Reader Command := fun ts => do
  let ts ← take [.word "const",.word "fixture",.eq] ts
  if let some rest := take [.lb] ts then
    let (xs,ts) ← array 32 rest
    return (.declare .fixture (.array xs),← take [.semi] ts)
  let (t,ts) ← arrayLikeRead ts
  return (.declare .fixture t,← take [.semi] ts)

def declaration : Reader Command
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::ts => do
    return (.shared,← take [.eq,.lc,.rc,.semi] ts)
  | ⟨.word "var",_⟩::⟨.word name,_⟩::ts => do
    let k ← match name with
      | "first" => some Name.first
      | "second" => some Name.second
      | _ => none
    let (xs,ts) ← array 32 (← take [.eq,.lb] ts)
    return (.declare k (.array xs),← take [.semi] ts)
  | _ => none

def commands (allowed : Option String) (localCalls : Bool) : Nat → Reader Program
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t::ts => do
    if localCalls && t.lexeme == .rc then return ([],t::ts)
    let (c,ts) ← if !localCalls && allowed.isNone && t.lexeme == .word "var" then
      declaration (t::ts) else call allowed (t::ts)
    let (cs,ts) ← commands allowed localCalls fuel ts
    return (c::cs,ts)

def sequenceOf (name : Option String) (ts : Tokens) : Option Program := do
  let (cs,[]) ← commands name false 32 ts | none
  return cs

def withFixture (ts : Tokens) : Option Program := do
  let (decl,ts) ← fixture ts
  let .declare _ (.array _) := decl | none
  let (name,ts) ← helper ts
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  let (cs,ts) ← commands (some name) true 32 ts
  let [] ← take [.rc,.word "f",.lp,.word "#spread",.word "fixture",.rp,.semi] ts | none
  return decl :: .spreadArgs :: cs

def parse (ts : Tokens) : Option Program := do
  if (take [.word "var",.word "threw"] ts).isSome then symbols ts
  else if (take [.word "const"] ts).isSome then withFixture ts
  else if (take [.word "function"] ts).isSome then
    let (name,ts) ← helper ts
    if let some (decl,ts) := fixture ts then
      return decl :: (← sequenceOf (some name) ts)
    sequenceOf (some name) ts
  else sequenceOf none ts

theorem helper_name {ts name rest} (ok : helper ts = some (name,rest)) :
    name = "checkFormatOfAssertionMessage" ∨ name = "assertThrows" := by
  unfold helper at ok
  obtain ⟨us,_,matchName⟩ := unpack ok
  cases us with
  | nil => cases matchName
  | cons t tail =>
    obtain ⟨kind,_⟩ := t
    cases kind <;> try cases matchName
    obtain ⟨_,good,more⟩ := unpack matchName
    obtain ⟨_,_,eq⟩ := unpack more
    cases eq
    exact of_decide_eq_true (guarded good)

end JsProof.Test262.HarnessArray
