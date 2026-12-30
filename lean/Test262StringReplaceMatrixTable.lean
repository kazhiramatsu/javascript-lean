import Test262StringReplaceMatrixItems

/-! The declaration is mandatory. The guard's callback is an assertion
failure, so no successful execution can treat it as an invoked matcher.
Every replacer is a strict function with exactly three parameters. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def declarations := ["function neverCalled() {",
  "assert.sameValue(true, false, \"unexpected call\");","}",
  "const g = $262.createRealm().global;"]

def action : Program → Option (Action × Program)
  | .action a::rest => some (a,rest)
  | .hook s::items => do
    let .returns v::.flags flag::.endHook t expected::rest ← take ["[Symbol.match]: true,"] items
      | none
    return (.replaceHook s flag v t expected,rest)
  | items => do
    let .mimic flag::tail ← take ["assert.throws(TypeError, () => {"] items | none
    return (.raises (.mimic flag),← take ["});"] tail)

def actions : Nat → List Action → Program → Option (List Action × Program)
  | 0,_,_ => none
  | fuel+1,rev,items => do
    if let some rest := take ["const replacer = {"] items then
      guard (!rev.isEmpty)
      return (rev.reverse,rest)
    let (a,more) ← action items
    actions fuel (a::rev) more

def twice := "return `${s}-${s}`;"

def functionBody : Program → Option (Body × Program)
  | .constant t::rest => some (.constant t,rest)
  | .simple p::rest => some (.slice p false,rest)
  | .assign p::rest => do return (.slice p true,← take [twice] rest)
  | _ => none

def rows : Nat → List Row → Program → Option (List Row × Program)
  | 0,_,_ => none
  | fuel+1,rev,.openRow name::items => do
    let start ← take ["\"use strict\";","assert.sameValue(this, undefined);"] items
    let (b,tail) ← functionBody start
    rows fuel (⟨name,b⟩::rev) (← take ["},"] tail)
  | _+1,rev,items => do
    guard (!rev.isEmpty)
    return (rev.reverse,← take ["};"] items)

end JsProof.Test262.StringReplaceMatrix
