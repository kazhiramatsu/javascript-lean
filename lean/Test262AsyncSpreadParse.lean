import Test262AsyncSpreadRead

/-!
No prefix acceptance. A callback checks both done and a property of its result. The nested client must use compareArray. A missing semicolon before the next assertion requires a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread.Read
open Destructuring.Read (take)
open AsyncDelegate (numberCheck afterCount reportTail)

def endAssertion (ts : Tokens) : Option Tokens := do
  let t := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: tail => tail
    | _ => ts
  let t ← take [.rp] t
  if (take [.rc] t).isSome then return t
  AsyncDelegate.statementEnd t

def result (s : Scene) (ts : Tokens) : Option (Test × Tokens) := do
  if let some tail := take [.word "done",.comma] ts then
    let (.flag b,t) ← datum tail | none
    return (.done b,← endAssertion t)
  if let some t := take [.word "Object",.dot,.word "keys",.lp,.word "value",.rp,.dot,
      .word "length",.comma] ts then
    guard (!s.arr.isSome)
    let ⟨.number n,_⟩ :: t := t | none
    return (.keys n,← endAssertion t)
  let t ← take [.word "value"] ts
  if s.arr.isSome then
    if let some t := take [.dot,.word "length",.comma] t then
      let ⟨.number n,_⟩ :: t := t | none
      return (.length n,← endAssertion t)
    let ⟨.number i,_⟩ :: t ← take [.lb] t | none
    let (v,t) ← datum (← take [.rb,.comma] t)
    return (.atIndex i v,← endAssertion t)
  let (name,t) ← key (← take [.dot] t)
  let (v,t) ← datum (← take [.comma] t)
  return (.own name v,← endAssertion t)

def assertion (s : Scene) (ts : Tokens) : Option (Test × Tokens) := do
  let t ← take [.word "assert"] ts
  if let some t := take [.dot,.word "sameValue",.lp] t then return ← result s t
  guard s.arr.isSome
  if let some t := take [.lp,.word "Array",.dot,.word "isArray",.lp,.word "value",.rp] t then
    return (.array,← endAssertion t)
  let ⟨.word method,_⟩ :: t ← take [.dot] t | none
  let t ← take [.lp,.word "value",.comma,.word "arr"] t
  let t ← endAssertion t
  if method == "notSameValue" then return (.distinct,t)
  guard (method == "compareArray" && s.bridge)
  return (.compare,t)

def checks (s : Scene) : Nat → Reader (List Test)
  | _,⟨.rc,line⟩ :: rest => some ([],⟨.rc,line⟩ :: rest)
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← assertion s ts
    let (other,t) ← checks s n t
    return (a :: other,t)

def observes (s : Scene) (xs : List Test) :=
  let done := xs.any (fun a => match a with | .done _ => true | _ => false)
  let output := xs.any (fun a => match a with
    | .done _ => false
    | .compare => true
    | _ => !s.bridge)
  done && output

def program (ts : Tokens) : Option Program := do
  let (arr,t) ← prefixArray ts
  let ((form,shape),t) ← AsyncGeneratorForm.generator body t
  let (client,t) ← scene arr shape t
  let (tests,t) ← checks client 20 t
  guard (observes client tests)
  let t ← reportTail t
  let t ← if client.bridge then
    take [.rc,.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] t else some t
  let (count,t) ← numberCheck "callCount" t
  let [] ← afterCount form t | none
  return ⟨form,client,tests,count⟩

end JsProof.Test262.AsyncSpread.Read
