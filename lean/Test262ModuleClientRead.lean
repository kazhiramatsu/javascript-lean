import Test262LiveTerms
import Test262ModuleSourceExport
import Test262ModuleImportReaction
import Test262AsyncFactoryObject
import Test262ThrowValueLaws

/-!
Standalone module clients of asyncTest, intrinsic AsyncFunction
and catch binding initialization. Require complete token consumption.
A dormant initializer must itself satisfy the module grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleClient
open Values

inductive Kind where
  | helper | noDone | declaration | guarded
  deriving DecidableEq, Repr

inductive Pattern where
  | shorthand (x : String)
  | renamed (key x : String)
  | element (x : String)
  deriving Repr

structure Clause where
  pattern : Pattern
  defaultValue : Nat
  deriving Repr

inductive Program where
  | helper
  | noDone (message : Text)
  | declaration (name : String) (result expected : Text)
  | guarded (first : Clause) (more : List Clause)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take sameLine)
open ModuleLive.Parse (binding)
open ModuleSourceRealm.Read (same ending)

def helper (ts : Tokens) : Option Program := do
  let t ← take [.word "asyncTest",.lp,.word "async"] ts
  guard (sameLine t)
  let [] ← take [.word "function",.lp,.rp,.lc,.rc,.rp,.semi] t | none
  return .helper

def noDone (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "asyncTest",.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str msg,_⟩::xs ← take [.word "new",.word "Error",.lp] t | none
  let [] ← take [.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi] xs | none
  return .noDone msg

def declaration (ts : Tokens) : Option Program := do
  let t ← take [.word "async"] ts
  guard (sameLine t)
  let (name,t) ← binding (← take [.word "function"] t)
  guard (name != "AsyncFunction" && name != "await" && name != "eval" && name != "arguments")
  let t ← take [.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let ⟨.str result,_⟩::t := t | none
  let t ← take [.semi,.rc,.word "var",.word "AsyncFunction",.eq,.lp,.word "async"] t
  guard (sameLine t)
  let t ← take ([(.word "function" : Lexeme),.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.semi] ++
    same ++ [.word name,.word "instanceof",.word "AsyncFunction",.comma,.word "true"]) t
  let t ← take [.word name,.lp,.rp,.dot,.word "then",.lp,.word "v"] (← ending t)
  guard (sameLine t)
  let ⟨.str expected,_⟩::t ← take ([(.arrow : Lexeme),.lc] ++ same) t | none
  let [] ← take [.comma,.word "v",.rp,.semi,.rc,.rp,.semi] t | none
  return .declaration name result expected

def localName (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← binding ts
  guard (x != "await" && x != "arguments" && x != "eval")
  return (x,t)

def pattern (ts : Tokens) : Option (Pattern × Lexeme × Tokens) := do
  if let some t := take [.lb] ts then
    let (x,t) ← localName t
    return (.element x,.rb,t)
  let (x,t) ← localName (← take [.lc] ts)
  if let some u := take [.colon] t then
    let (y,u) ← localName u
    return (.renamed x y,.rc,u)
  return (.shorthand x,.rc,t)

def clause (ts : Tokens) : Option (Clause × Tokens) := do
  let (p,close,t) ← pattern (← take [.word "try",.lc,.rc,.word "catch",.lp] ts)
  let ⟨.number n,_⟩::t ← take [.eq,.word "await"] t | none
  return (⟨p,n⟩,← take [close,.rp,.lc,.rc] t)

def clauses : Nat → Tokens → Option (List Clause)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← clause t
    return c :: (← clauses n t)

def read : Kind → Tokens → Option Program
  | .helper,ts => helper ts
  | .noDone,ts => noDone ts
  | .declaration,ts => declaration ts
  | .guarded,ts => do
    let first::more ← clauses 32 ts | none
    return .guarded first more

end Read
end JsProof.Test262.ModuleClient
