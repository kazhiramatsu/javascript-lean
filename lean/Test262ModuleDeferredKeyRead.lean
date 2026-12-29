import Test262ModuleDeferredSyntax

/-!
Each operation consumes its full JavaScript expression or statement,
including the receiver, field initializer and exception handler.
No trigger is inferred from the test name or assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred.Read
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleNamespace (Key)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)

def key : Reader Key
  | ⟨.str s,_⟩ :: t => do
    let name ← Modules.Parse.ascii s
    guard (["then","exported","notExported"].contains name)
    return (.name name,t)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => some (.fresh,t)
  | ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "toStringTag",_⟩ :: t => some (.tag,t)
  | _ => none

def attempt := [Lexeme.word "try",Lexeme.lc]
def caught := [Lexeme.rc,.word "catch",.lp,.word "_",.rp,.lc,.rc]
def access := [Lexeme.lb,.word "key",.rb]
def inheritBase := [Lexeme.word "const",.word "obj",.eq,.word "Object",.dot,
  .word "create",.lp,.word "ns",.rp,.semi]

def construct := [Lexeme.rc,.semi] ++ attempt ++ [.word "new",.word "B",.lp,.rp,.semi] ++ caught

-- Preserve both the return line restriction and the ASI after the
-- method-bearing object literal.
def method (ts : Tokens) : Option Tokens := do
  let ⟨.word "super",false⟩ :: t ← take [.word "let",.word "obj",.eq,.lc,.word "superGet",
    .lp,.word "key",.rp,.lc,.word "return"] ts | none
  let ⟨.word "Object",true⟩ :: t ← take (access ++ [.semi,.rc,.rc]) t | none
  take [.dot,.word "setPrototypeOf",.lp,.word "obj",.comma,.word "ns",.rp,.semi,
    .word "obj",.dot,.word "superGet",.lp,.word "key",.rp,.semi] t

def subclass (k : Key) (ts : Tokens) : Option (Operation × Tokens) := do
  let ⟨.word "ns",false⟩ :: t ← take [.word "class",.word "A",.lc,.word "constructor",.lp,
    .rp,.lc,.word "return"] ts | none
  let t ← take [.semi,.rc,.rc,.semi,.word "class",.word "B",.word "extends",.word "A",.lc] t
  if let some u := take [.lb,.word "key",.rb,.eq] t then
    let ⟨.number n,_⟩ :: rest := u | none
    return (.field k n,← take (.semi :: construct) rest)
  let ⟨.number n,_⟩ :: rest ← take [.word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,
    .semi,.word "super",.lb,.word "key",.rb,.eq] t | none
  return (.superSet k n,← take ([.semi,.rc] ++ construct) rest)

def keyed (k : Key) (ts : Tokens) : Option (Operation × Tokens) := do
  if let some t := take attempt ts then
    if let some u := take ([.word "delete",.word "ns"] ++ access ++ [.semi] ++ caught) t then
      return (.remove k,u)
    let ⟨.str v,_⟩ :: rest ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ns",
      .comma,.word "key",.comma,.lc,.word "value",.colon] t | none
    return (.define k v,← take ([.rc,.rp,.semi] ++ caught) rest)
  if let some t := take inheritBase ts then
    if let some u := take (.word "obj" :: access ++ [.semi]) t then return (.read .inherited k,u)
    return (.contains .inherited k,← take [.word "key",.word "in",.word "obj",.semi] t)
  if let some u := take (.word "ns" :: access ++ [.semi]) ts then return (.read .direct k,u)
  if let some u := take [.word "key",.word "in",.word "ns",.semi] ts then return (.contains .direct k,u)
  if let some u := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
      .word "ns",.comma,.word "key",.rp,.semi] ts then return (.descriptor k,u)
  if let some u := method ts then return (.read .method k,u)
  subclass k ts

end JsProof.Test262.ModuleDeferred.Read
