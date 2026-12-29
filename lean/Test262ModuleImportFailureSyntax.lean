import Test262ModuleImportFailureError
import Test262ModuleImportValuesSyntax
import Test262LiveEnv

/-!
Top-level awaits in an exported declaration can fail before the
binding is initialized. Keep the remaining exports in the static
record and statement list even when their initializers are unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleImportFailure
open Values

inductive Input where
  | literal (d : Datum)
  | reject (typeError : Bool) (message : Text)
  deriving Repr

structure Item where
  name : String
  input : Input
  deriving Repr

structure Client where
  request : String
  message : Text
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take name literal)
open ModuleCoordination.Read (arrow)
open ModuleAsync.Read (sameLine)
open ModuleSourceRealm.Read (same ending)

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some (d,t) := literal ts then return (.literal d,t)
  let ⟨.word family,_⟩ :: ⟨.lp,_⟩ :: ⟨.str msg,_⟩ :: t ←
    take [.word "Promise",.dot,.word "reject",.lp,.word "new"] ts | none
  guard (family = "TypeError" ∨ family = "RangeError")
  return (.reject (family == "TypeError") msg,← take [.rp,.rp] t)

def item : Reader Item := fun ts => do
  let t ← take [.word "export"] ts
  let head : Option (String × Tokens) := if let some u := take [.word "default"] t then some (ModuleTree.internal,u) else do
    let (x,u) ← name (← take [.word "const"] t)
    return (x,← take [.eq] u)
  let (x,t) ← head
  let (rhs,t) ← input (← take [.word "await"] t)
  return (⟨x,rhs⟩,← ModuleLive.Parse.terminate t)

def items : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (cmd,t) ← item ts
    return cmd::(← items n t)

def body (ts : Tokens) := items ts.length ts

def client (ts : Tokens) : Option Client := do
  let (req,t) ← ModuleImportValues.Read.request ts
  let t ← take [.dot,.word "then",.lp,.lp,.rp] t
  let t ← take [.lc,.word "throw"] (← arrow t)
  guard (sameLine t)
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] t | none
  let t ← take [.rp,.semi,.rc,.comma,.lp,.word "err",.rp] t
  let t ← take [.lc,.word "assert",.lp,.word "err",.word "instanceof",.word "TypeError",.rp,.semi]
    (← arrow t)
  let t ← ending (← take (same ++ [.word "err",.dot,.word "constructor",.comma,.word "TypeError"]) t)
  let ⟨.str msg,_⟩ :: t ← take (same ++ [.word "err",.dot,.word "message",.comma]) t | none
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]
    (← ending t) | none
  return ⟨req,msg⟩

end Read
end JsProof.Test262.ModuleImportFailure
