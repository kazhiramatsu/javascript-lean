import Test262PromiseDictionarySyntax
import Test262PromiseExecutorLex
import Test262PromiseTryRead
import Test262GeneratorMetaRealm

/-!
All four shapes stop before any promise job can be enqueued. Retain the actual operator and assignment order in every constructor. Restrict declaration names to disjoint local bindings, preserve omitted executor arguments and reject repeated function declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

structure Checkpoint where
  op : Variant
  body : PromiseExecutor.Body
  expected : Text
  deriving Repr, Lean.ToExpr

structure Shape where
  params : Nat
  kind : Text
  length : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | sequence (steps : List Checkpoint)
  | invalid (op : Variant) (custom : Bool) (expected : PromiseTry.ExceptionKind)
  | constructed (op : Variant) (checks : Shape)
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine message)
open PromiseDictionary.Read (call)
open PromiseExecutor (reset constructorBody descriptor startCatch endCatch checkpoint)

def trial (used : List String) (ts : Tokens) : Option (String × Checkpoint × Tokens) := do
  let ts ← reset used.isEmpty ts
  let ⟨.word name,_⟩ :: t ← take [.word "function"] ts | none
  guard (["fn1","fn2","fn3","fn4","fn5","fn6","fn7","fn8"].contains name &&
    !used.contains name)
  let (body,t) ← constructorBody t
  let (.throwsOnGet,t) ← descriptor name t | none
  let (true,t) ← startCatch t | none
  let (op,t) ← call t
  let t ← take [.word name,.comma,.lc,.rc,.rp,.semi] t
  let (expected,t) ← checkpoint (← endCatch true t)
  return (name,⟨op,body,expected⟩,t)

def rows : Nat → List String → Tokens → Option (List Checkpoint)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,used,ts => do
    let (name,c,t) ← trial used ts
    return c::(← rows n (name::used) t)

def checkpoints (t : Tokens) : Option Program := do
  let a::b ← rows 8 [] t | none
  return .sequence (a::b)

def bad (t : Tokens) : Option Program := do
  let custom := take [.word "var",.word "CustomPromise",.eq,.word "function",.lp,.rp,.lc] t
  let t ← if let some t := custom then take [.semi] (← PromiseExecutor.thrown t) else some t
  let t ← take [.word "assert",.dot,.word "throws",.lp] t
  let (want,t) ← PromiseTry.readKind t
  let (v,t) ← call (← take [.comma,.word "function",.lp,.rp,.lc] t)
  let t ← if custom.isSome then take [.word "CustomPromise",.comma,.lc,.rc] t
      else take [.word "eval"] t
  let [] ← message (← take [.rp,.semi,.rc] t) | none
  return .invalid v custom.isSome want

def equal (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t

def guardTarget (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "error",.eq,.word "new",.word "Test262Error",.lp,
    .rp,.semi,.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc] t
  let t ← take [.word "if",.lp,.word "new",.dot,.word "target",.word "!==",
    .word "Constructor",.rp,.lc,.word "throw"] t
  guard (sameLine t)
  take [.word "error",.semi,.rc] t

def shape (t : Tokens) : Option (Shape × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "arguments",.dot,.word "length",.comma] (← equal t) | none
  let ⟨.str s,_⟩::t ← take [.word "typeof",.word "executor",.comma] (← equal (← message t)) | none
  let ⟨.number arity,_⟩::t ← take [.word "executor",.dot,.word "length",.comma]
    (← equal (← message t)) | none
  return (⟨n,s,arity⟩,← message t)

def supplied (t : Tokens) : Option Program := do
  let (c,t) ← shape (← guardTarget t)
  let t ← take [.word "executor",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,
    .word "function",.lp,.rp,.lc,.rc,.rp,.semi,.rc] t
  let t ← take [.word "Constructor",.dot,.word "resolve",.eq,.word "function",.lp,
    .word "v",.rp,.lc,.word "return"] t
  guard (sameLine t)
  let (v,t) ← call (← take [.word "v",.semi,.rc,.semi] t)
  let [] ← take [.word "Constructor",.comma,.lc,.word "a",.colon,.number 1,.rc,.rp,.semi] t | none
  return .constructed v c

end Read

def parse (t : Tokens) := Read.bad t <|> Read.supplied t <|> Read.checkpoints t
end JsProof.Test262.PromiseDictionaryGate
