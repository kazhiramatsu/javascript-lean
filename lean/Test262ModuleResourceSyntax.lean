import Test262ModuleResourceMethod
import Test262ModuleCoordinationSyntax
import Test262ModuleSourceExport

/-!
The entry may import the flag and the resource from one dependency.
The provider and the self-contained form check the flag twice, with
one mutable cell shared between the module and its disposer. Await
operands are numeric literals, so none can introduce an extra job
through a thenable. Only unshadowed names denote the built-ins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open Modules (File)
open Values

inductive Site where
  | self | provider
  deriving Repr, DecidableEq

structure Hook where
  site : Site
  mode : Mode
  initial : Bool
  inside : Bool
  assignment : Bool
  before : Bool
  waits : List Nat
  deriving Repr, DecidableEq

inductive Scope where
  | bare (kind : Resources.Kind)
  | blocks (kind : Resources.Kind)
  | returnsNumber (n : Nat)
  deriving Repr, DecidableEq

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine)
open ModuleSourceRealm.Read (ending same)
open ModuleCoordination.Read (fromShared)
open ModuleSourceBinding.Read (parse Parsed parsed)

def hint (ts : Tokens) : Option (Resources.Kind × Tokens) := do
  if let some t := take [.word "await"] ts then
    guard (sameLine t)
    let u ← take [.word "using"] t
    guard (sameLine u)
    return (.async,u)
  let u ← take [.word "using"] ts
  guard (sameLine u)
  return (.sync,u)

def methodHead (ts : Tokens) : Option (Resources.Kind × Tokens) := do
  let t ← take [.lc] ts
  if let some u := take [.word "async"] t then
    guard (sameLine u)
    return (.async,← take [.lb,.word "Symbol",.dot,.word "asyncDispose",.rb,.lp,.rp,.lc] u)
  return (.sync,← take [.lb,.word "Symbol",.dot,.word "dispose",.rb,.lp,.rp,.lc] t)

def flag : Tokens → Option (Bool × Tokens)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | _ => none

def checkFlag (ts : Tokens) : Option (Bool × Tokens) := do
  let (expected,t) ← flag (← take (same ++ [.word "disposed",.comma]) ts)
  return (expected,← ending t)

def checkNotDisposed (ts : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "disposed",.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩ :: u ← take [.word "new",.word "Error",.lp] t | none
  take [.rp,.semi,.rc] u

def waits : Tokens → List Nat × Tokens
  | ⟨.word "await",_⟩ :: ⟨.number x,_⟩ :: ⟨.semi,_⟩ :: t =>
    let (n,r) := waits t
    (x::n,r)
  | t => ([],t)

def done := take [.word "$DONE",.lp,.rp,.semi]

def update (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← flag (← take [.word "disposed",.eq] ts)
  return (b,← take [.semi] t)

def own (ts : Tokens) : Option Hook := do
  let (initial,t) ← flag (← take [.word "var",.word "disposed",.eq] ts)
  let (key,t) ← methodHead (← take [.semi,.word "var",.word "resource",.eq] t)
  let (inside,t) ← checkFlag t
  let (assigned,t) ← update t
  let (kind,t) ← hint (← take [.rc,.rc,.semi] (← done t))
  let (before,[]) ← checkFlag (← take [.word "_",.eq,.word "resource",.semi] t) | none
  return ⟨.self,← Mode.select kind key,initial,inside,assigned,before,[]⟩

def supplier (ts : Tokens) : Option Hook := do
  let (initial,t) ← flag (← take [.word "export",.word "let",.word "disposed",.eq] ts)
  let (kind,t) ← hint (← take [.semi] t)
  let (key,t) ← methodHead (← take [.word "resource",.eq] t)
  let (n,t) := waits (← checkNotDisposed t)
  guard (key == .async || n.isEmpty)
  let (assigned,t) ← update t
  let [] ← checkNotDisposed (← take [.rc,.rc,.semi,.word "export",.lc,.word "resource",.rc,.semi] t)
    | none
  return ⟨.provider,← Mode.select kind key,initial,false,assigned,false,n⟩

def importer (ts : Tokens) : Option String := do
  let (name,t) ← fromShared ["disposed","resource"] ts
  let [] ← done (← ending (← take [.word "assert",.lp,.word "disposed"] t)) | none
  return name

def scope (ts : Tokens) : Option Scope := do
  let (k,t) ← hint ts
  if let some u := take [.word "x",.eq] t then
    if let some [] := take [.word "null",.semi] u then return .bare k
    guard (k == .async)
    let t ← take [.lc,.lb,.word "Symbol",.dot,.word "asyncDispose",.rb,.lp,.rp,.lc,.word "return"] u
    guard (sameLine t)
    let ⟨.number n,_⟩ :: t := t | none
    let [] ← take [.semi,.rc,.comma,.rc,.semi] t | none
    return .returnsNumber n
  let (inner,t) ← hint (← take [.word "z",.eq,.word "null",.semi,.lc] t)
  guard (inner == k)
  let t ← take ([.word "z",.eq,.word "undefined",.semi,.rc] ++ same ++ [.word "z",.comma,.word "null"]) t
  let (key,t) ← methodHead (← take [.word "if",.lp,.word "true",.rp,.lc,.word "const",.word "obj",.eq]
    (← ending t))
  guard (key == .sync)
  let (last,t) ← hint (← take [.rc,.rc,.semi] t)
  guard (last == k)
  let t ← take ([.word "z",.eq,.word "obj",.semi] ++ same ++ [.word "z",.comma,.word "obj"]) t
  let [] ← take [.rc] (← ending t) | none
  return .blocks k

end Read
end JsProof.Test262.ModuleResource
