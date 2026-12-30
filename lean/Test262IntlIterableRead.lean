import Test262IntlIterableBody

/-!
Bind both methods to a fresh local ListFormat. The identifier table
excludes globals, assertion names, the local constructor and helper
bindings. Arrow assertions cannot contain a line break before =>.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
namespace Read

def names := ["iter","iterator_close_call_return","iterator_step_throw","iterator_value_throw",
  "get_iterator_throw_error","iterable_of_strings","iterable_of_strings_and_number"]

def empty (ts : Tokens) : Option Program := do
  let suffix : List Lexeme := [.lp,.word "undefined",.rp,.rp,.semi]
  if let some [] := take (same ++ [.str [],.comma,.word "lf",.dot,.word "format"] ++ suffix) ts then
    return .empty .format
  let [] ← take ([.word "assert",.dot,.word "compareArray",.lp,.lb,.rb,.comma,.word "lf",.dot,
    .word "formatToParts"] ++ suffix) ts | none
  return .empty .parts

def invoke (name : String) : Reader Method := fun ts => do
  let (m,t) ← method (← take [.word "lf",.dot] ts)
  return (m,← take [.lp,.word name,.rp] t)

def observe (name : String) : Reader (Method × Expected) := fun ts => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp] ts then
    let ⟨.word kind,_⟩::t := t | none
    let expected ← match kind with
      | "TypeError" => some Expected.type
      | "CustomError" => some Expected.custom
      | _ => none
    let ⟨.arrow,false⟩::⟨.lc,_⟩::t ← take [.comma,.lp,.rp] t | none
    let (m,t) ← invoke name t
    return ((m,expected),← message (← take [.rc] t))
  let (m,t) ← invoke name ts
  return ((m,.success),← take [.semi] t)

def script (custom : Bool) (name : String) (ts : Tokens) : Option Program := do
  guard (names.any (fun s => s == name))
  let (entry,t) ← body ts
  guard (declared entry = custom)
  let ((m,expected),t) ← observe name t
  guard (expected ≠ .custom ∨ custom)
  if let .acquireFailure := entry then
    guard t.isEmpty
    return .observe m entry ⟨expected,none,false⟩
  let t ← take (same ++ [.word name,.dot,.word "count",.comma]) t
  let (n,t) ← natural t
  let t ← take [.rp,.semi] t
  let closed := hasReturn entry
  if closed then
    let [] ← take (same ++ [.word name,.dot,.word "returnIsCalled",.comma,.word "true",.rp,.semi]) t
      | none
  else guard t.isEmpty
  return .observe m entry ⟨expected,some n,closed⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let ctor := take [.word "function",.word "CustomError",.lp,.rp,.lc,.rc] ts
  let t ← take [.word "let",.word "lf",.eq,.word "new",.word "Intl",.dot,.word "ListFormat",
    .lp,.rp,.semi] (ctor.getD ts)
  if let ⟨.word "let",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::rest := t then
    return ← Read.script ctor.isSome name rest
  guard ctor.isNone
  Read.empty t
end JsProof.Test262.IntlIterable
