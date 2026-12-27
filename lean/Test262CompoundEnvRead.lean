import Test262CompoundEnvSyntax

/-!
Read the complete strict closure or sloppy with / eval script.
Reject escaped text to protect the raw Use Strict Directive.
Keep the eval source as text until its own parse at execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)
open JsProof.Test262.Runtime (Lexeme)

def lexAll (s : String) : Result Tokens :=
  if (bytes s).any (· == '\\') then reject "syntax" "escaped token or directive"
  else Compound.lexAll s

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
def numeric (ts : Tokens) : Option (V × Tokens) := do
  let (.primitive (.number v),t) ← literal ts | none
  return (.primitive (.number v),t)

def operation (ts : Tokens) : Option (Binary × Tokens) := do
  let (.binary op,t) ← Compound.Read.operator (← take [.word "x"] ts) | none
  return (op,t)

def body (ts : Tokens) : Option (V × Tokens) := do
  let t ← take [.lp,.rp,.lc,.word "delete",.word "this",.dot,.word "x",.semi,.word "return"] ts
  sameLine t
  let (x,t) ← numeric t
  return (x,← take [.semi,.rc] t)

def getter (s : String) (ts : Tokens) : Option (V × Tokens) := do
  let (x,t) ← body (← take [.word "var",.word s,.eq,.lc,.word "get",.word "x"] ts)
  return (x,← take [.rc,.semi] t)

def update (old : V) (ts : Tokens) : Option (Update × Tokens) := do
  let (op,t) ← operation ts
  let (rhs,t) ← numeric t
  return (⟨old,op,rhs⟩,← take [.semi] t)

def assertion (path : List Lexeme) (ts : Tokens) : Option (V × Tokens) := do
  let t ← take path (← take [.word "if",.lp] ts)
  let (expected,t) ← numeric (← take [.word "!=="] t)
  let t ← take [.rp,.lc,.word "throw"] t
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← take path (← take [.plus,.lp] t)
  return (expected,← take [.rp,.rp,.semi,.rc] t)

def path (s : String) := [Lexeme.word s,.dot,.word "x"]
def enter (s : String) := take [.word "with",.lp,.word s,.rp,.lc]

def outerX (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← numeric (← take [.word "var",.word "x",.eq] ts)
  return (v,← take [.semi] t)

def single (placement : Outer) (ts : Tokens) : Option (Recreate × Tokens) := do
  let (original,t) ← outerX ts
  let (old,t) ← getter "scope" t
  let (assign,t) ← update old (← enter "scope" t)
  let (inner,t) ← assertion (path "scope") (← take [.rc] t)
  let (outer,t) ← assertion [.word "x"] t
  return (⟨placement,original,assign,inner,outer⟩,t)

def nested (ts : Tokens) : Option Recreate := do
  let (original,t) ← numeric (← take [.word "var",.word "outerScope",.eq,.lc,.word "x",.colon] ts)
  let (old,t) ← getter "innerScope" (← take [.rc,.semi] t)
  let (assign,t) ← update old (← enter "innerScope" (← enter "outerScope" t))
  let (inner,t) ← assertion (path "innerScope") (← take [.rc,.rc] t)
  let (outer,[]) ← assertion (path "outerScope") t | none
  return ⟨.nested,original,assign,inner,outer⟩

def defineGlobal (ts : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,
    .str (GeneratorMeta.ascii "x"),.comma,.lc,.word "configurable",.colon,.word "true",
    .comma,.word "get",.colon,.word "function"] ts
  let (value,t) ← body t
  return (value,← take [.rc,.rp,.semi] t)

def increment (ts : Tokens) : Option Tokens := do
  let t ← take [.word "count"] ts
  sameLine t
  take [.increment,.semi] t

def strictCall (old : V) (ts : Tokens) : Option (Update × Tokens) := do
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.str (GeneratorMeta.ascii "use strict"),
    .semi,.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] ts
  sameLine t
  let (op,t) ← update old (← increment (← take [.arrow,.lc] t))
  let t ← increment (← take [.rc,.rp,.semi] (← increment t))
  return (op,← take [.rc,.rp,.lp,.rp,.semi] t)

def deleted (ts : Tokens) : Option Deleted := do
  let ⟨.number n,_⟩::t ← take [.word "var",.word "count",.eq] ts | none
  let t ← take [.semi] t
  let (w,op,t) ← if let some (old,rest) := getter "scope" t then do
    let (op,t) ← strictCall old (← enter "scope" rest)
    pure (true,op,← take [.rc] t)
  else do
    let (old,t) ← defineGlobal t
    let (op,t) ← strictCall old t
    pure (false,op,t)
  let (v,t) ← numeric (← take [.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] t)
  let obj := if w then "scope" else "this"
  let [] ← take [.rp,.semi,.word "assert",.lp,.bang,.lp,.str (GeneratorMeta.ascii "x"),
    .word "in",.word obj,.rp,.rp,.semi] t | none
  return ⟨w,n,op,v⟩

def inner (source : Text) : Option V := do
  guard (source.all (fun c => c ≤ 127))
  let .ok ts := Compound.lexAll (String.ofList (source.map Char.ofNat)) | none
  let (value,[]) ← outerX ts | none
  return value

def shadow (ts : Tokens) : Option Shadow := do
  let (v,t) ← outerX ts
  let (op,t) ← operation (← take [.word "var",.word "innerX",.eq,.lp,.word "function",.lp,.rp,.lc] t)
  let (.string source,t) ← stringKey (← take [.lp,.word "eval",.lp] t) | none
  let (rhs,t) ← numeric (← take [.rp,.comma] t)
  let t ← take [.rp,.semi,.word "return"] t
  sameLine t
  let (a,t) ← assertion [.word "innerX"] (← take [.word "x",.semi,.rc,.rp,.lp,.rp,.semi] t)
  let (b,t) ← assertion [.word "x"] t
  let [] ← take [.rc,.word "testCompoundAssignment",.lp,.rp,.semi] t | none
  return ⟨⟨v,op,rhs⟩,source,a,b⟩
end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take
      [.word "function",.word "testCompoundAssignment",.lp,.rp,.lc] ts then
    return .shadow (← Read.shadow t)
  if let some t := ProtoRealm.Read.take [.word "function",.word "testFunction",.lp,.rp,.lc] ts then
    let (test,t) ← Read.single .local t
    let [] ← ProtoRealm.Read.take [.rc,.word "testFunction",.lp,.rp,.semi] t | none
    return .recreate test
  if let some (test,[]) := Read.single .global ts then return .recreate test
  if let some test := Read.nested ts then return .recreate test
  return .deleted (← Read.deleted ts)
end JsProof.Test262.CompoundEnv
