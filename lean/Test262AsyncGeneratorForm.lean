import Test262AsyncDelegateRead
import Test262AsyncDelegateClass

/-!
Common generated async generator declaration profiles. The supplied reader
consumes every statement after the callCount increment and returns the
tokens immediately before the closing brace. The declaration and expression
forms share the private getter, own-property and invocation rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorForm
open Destructuring.Read (take)
open AsyncDelegate (Form Tokens Reader privateGetter privateChecks statementEnd iter)

variable {α : Type}

def block (read : Reader α) (ts : Tokens) : Option (α × Tokens) := do
  let t ← take [.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi] ts
  let (value,t) ← read t
  return (value,← take [.rc] t)

def classForm (read : Reader α) (ts : Tokens) : Option ((Form × α) × Tokens) := do
  let assignment := take [.word "var",.word "C",.eq] ts
  let t ← if let some t := assignment then take [.word "class",.lc] t else
      take [.word "class",.word "C",.lc] ts
  let stat := take [.word "static"] t
  let ⟨.star,false⟩ :: ⟨.word name,_⟩ :: t ← take [.word "async"] (stat.getD t) | none
  guard (name == "#gen" || name == "gen")
  let hidden := name == "#gen"
  let (value,t) ← block read t
  let t ← if hidden then privateGetter stat.isSome t else some t
  let t ← take [.rc] t
  let t ← if assignment.isSome then statementEnd t else some t
  let result := (Form.classMethod assignment.isSome stat.isSome hidden,value)
  if hidden then return (result,← privateChecks stat.isSome t)
  let t ← take [.word "var",.word "gen",.eq,.word "C",.dot] t
  let t ← if stat.isSome then some t else take [.word "prototype",.dot] t
  return (result,← take [.word "gen",.semi] t)

def expression (read : Reader α) : Reader (Form × α)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => do
    let named := take [.word "g"] ts
    let (value,t) ← block read (named.getD ts)
    return ((.expression named.isSome,value),← take [.semi] t)
  | ⟨.lc,_⟩ :: ⟨.word "async",_⟩ :: ⟨.star,false⟩ :: ⟨.word "method",_⟩ :: ts => do
    let (value,t) ← block read ts
    return ((.object,value),← take [.rc,.dot,.word "method",.semi] t)
  | _ => none

def declaration (read : Reader α) : Reader (Form × α)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ⟨.word "gen",_⟩ :: ts => do
    let (value,t) ← block read ts
    return ((.declaration,value),t)
  | ts => do
    if let some t := take [.word "var",.word "gen",.eq] ts then return ← expression read t
    classForm read ts

def generator (read : Reader α) (ts : Tokens) : Option ((Form × α) × Tokens) := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  let ((form,value),t) ← declaration read t
  return ((form,value),← iter form t)

theorem selection (read : Reader α) (ts rest : Tokens) (form : Form) (value : α)
    (_ : generator read ts = some ((form,value),rest)) :
    AsyncDelegate.select form = some form.selection := AsyncDelegate.selected form

end JsProof.Test262.AsyncGeneratorForm
