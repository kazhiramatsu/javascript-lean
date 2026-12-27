import Test262CallRead

/-! Resolve the syntactic path of the method twice if the caller
saves a reference after invoking it. The final observer consumes the
entire tail, including the two Promise reactions where required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls.Read
open Destructuring.Read (take items)
open JsProof.Test262.Runtime (Lexeme)

def memberPath : Form → Option (List Lexeme)
  | .object => some [.word "obj",.dot,.word "method"]
  | .classMethod _ true _ => some [.word "C",.dot,.word "method"]
  | .classMethod _ false false => some [.word "C",.dot,.word "prototype",.dot,.word "method"]
  | .classMethod _ false true => some [.word "new",.word "C",.lp,.rp,.dot,.word "method"]
  | _ => none

def save (path : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([Lexeme.word "var",.word "ref",.eq] ++ path ++ [.semi]) ts

def callee (f : Form) (ts : Tokens) : Option (Route × Tokens) := do
  match memberPath f with
  | none => return (.direct,← take [.word "ref",.lp] ts)
  | some path =>
    if let some rest := save path ts then
      return (.extract,← take [.word "ref",.lp] rest)
    return (.member,← take (path ++ [.lp]) ts)

private def syncObserver (form : Form) (route : Route) (ts : Tokens) :
    Option (Route × Nat × Tokens) := do
  let ts ← take [.semi] ts
  let saved := if route == .member then
    (memberPath form).bind fun path => save path ts else none
  let (n,tail) ← AsyncDelegate.numberCheck "callCount" (saved.getD ts)
  return (if saved.isSome then .memberThenSave else route,n,tail)

def observe (m : Method) (route : Route) (ts : Tokens) : Option (Route × Nat × Tokens) := do
  if m.kind.asynchronous then
    let (n,tail) ← AsyncParams.Read.countObserver false (← take [.dot,.word "then",.lp] ts)
    return (route,n,tail)
  syncObserver m.form route ts

def program (ts : Tokens) : Option Program := do
  let (arr,ts) ← if let some more := take [.word "var",.word "arr",.eq] ts then do
    let (values,rest) ← dense more
    pure (some values,← take [.semi] rest)
  else pure (none,ts)
  let ⟨.number initial,_⟩ :: ⟨.semi,_⟩ :: rest ← take [.word "var",.word "callCount",.eq] ts | none
  let (m,ts) ← functionDef rest <|> objectDef rest <|> classDef rest
  let (route,ts) ← callee m.form ts
  let (inputs,ts) ← items .rp none argument ts.length ts
  let request := take [.dot,.word "next",.lp,.rp] ts
  let (path,n,[]) ← observe m route (request.getD ts) | none
  -- Saving an instance path after the call would construct a second
  -- receiver. This single-receiver fragment does not model that case.
  if let .classMethod _ false true := m.form then guard (path != .memberThenSave)
  return ⟨arr,initial,m,path,inputs,request.isSome,n⟩

end JsProof.Test262.ArgumentCalls.Read
