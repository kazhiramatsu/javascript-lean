import Test262AsyncGeneratorQueueBody

/-!
Each client nests its next request before closing the current callback. Its last handler installs then($DONE, $DONE). Earlier requests use catch($DONE). A resolver call is attached to the exact request expression it follows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue.Read
open Destructuring.Read (take)

def external (scope : Scope) (ts : Tokens) : Option Tokens := do
  guard (scope.promise ≠ .none)
  take [.word "promise"] ts

def thrown (scope : Scope) (ts : Tokens) : Option (Reason × Tokens) := do
  if let some t := named scope.global ts then return (.saved,t)
  if let some t := external scope ts then return (.promise,t)
  if let some t := take [.word "new",.word "Error"] ts then return (.fresh false,← stringArg t)
  guard (scope.global = .subclass)
  return (.fresh true,← take [.word "new",.word "Err"] ts)

def request (s : Scope) (ts : Tokens) : Option (Request × Tokens) := do
  let t ← take [.word s.iterator,.dot] ts
  if let some t := take [.word "next",.lp,.rp] t then return (.next,t)
  if let some t := take [.word "throw",.lp] t then
    let (reason,t) ← thrown s t
    return (.raise reason,← take [.rp] t)
  let t ← take [.word "return",.lp] t
  if let some t := external s t then return (.wait,← take [.rp] t)
  let (v,t) ← AsyncGen.scalar t
  return (.ret v,← take [.rp] t)

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: rest => some (true,rest)
  | ⟨.word "false",_⟩ :: rest => some (false,rest)
  | _ => none

def field (name key : String) (ts : Tokens) :=
  do take [.word name,.dot,.word key,.comma] (← same ts)

def expected (s : Scope) (ts : Tokens) : Option (Expectation × Tokens) := do
  let t ← take [.dot,.word "then",.lp] ts
  if let some t := take [.word "$DONE",.comma,.word "function",.lp,.word "err",.rp,.lc] t then
    let t ← take [.word "err",.comma] (← same t)
    if let some t := external s t then return (.rejection true,← endAssertion t)
    return (.rejection false,← endAssertion (← named s.global t))
  let ⟨.word name,_⟩ :: t ← take [.word "function",.lp] t | none
  guard (name == "ret" || name == "result")
  let t ← take [.rp,.lc] t
  let (v,t) ← AsyncGen.scalar (← field name "value" t)
  let (done,t) ← boolean (← field name "done" (← endAssertion t))
  return (.item v done,← endAssertion t)

def release (s : Scope) (ts : Tokens) : Option (Option Values.Datum × Tokens) := do
  if let some t := take [.word "resolve",.lp] ts then
    guard (s.promise = .resolver)
    let (v,t) ← AsyncGen.scalar t
    return (some v,← take [.rp,.semi] t)
  return (none,ts)

def links (scope : Scope) : Nat → Reader (List Link)
  | 0,_ => none
  | fuel+1,ts => do
    let (op,t) ← request scope ts
    let (observation,t) ← expected scope t
    if let some t := take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t then
      let (value,t) ← release scope t
      return ([⟨op,observation,value⟩],t)
    let (nested,t) ← links scope fuel t
    let t ← take [.rc,.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] t
    let (value,t) ← release scope t
    return (⟨op,observation,value⟩ :: nested,t)

end JsProof.Test262.AsyncGeneratorQueue.Read
