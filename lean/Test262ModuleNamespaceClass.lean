import Test262ModuleNamespaceExpression

/-!
Class constructors returning a namespace and super property assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def setterBody : Reader Setter
  | ⟨.word "set",_⟩ :: ⟨.word key,_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (parameter,⟨.rp,_⟩ :: ⟨.lc,_⟩ :: stmts) ← binding ts | none
    let (dest,⟨.eq,_⟩ :: ⟨.word rhs,_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← binding stmts | none
    guard (dest != parameter && (rhs == parameter || rhs == "this"))
    return (⟨key,dest,rhs == "this"⟩,rest)
  | _ => none

def baseClass (x : String) : Reader Action
  | ⟨.lc,_⟩ :: ⟨.word "constructor",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.lc,_⟩ :: ⟨.word "return",_⟩ :: t@⟨.word _,false⟩ :: rest => do
    let (receiver,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: more) ← binding (t::rest) | none
    if let ⟨.rc,_⟩ :: tail := more then return (.base x receiver none,tail)
    let (setter,⟨.rc,_⟩ :: tail) ← setterBody more | none
    return (.base x receiver (some setter),tail)
  | _ => none

def subclass (x parent : String) : Reader Action
  | ⟨.lc,_⟩ :: ⟨.word "constructor",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ ::
    ⟨.word "super",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ ::
    ⟨.word "super",_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (v,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: ⟨.rc,_⟩ :: tail) ← literal ts | none
    return (.derived x parent key v,tail)
  | _ => none

def newCall : Reader String
  | ⟨.word "new",_⟩ :: ts => do
    let (x,⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest) ← binding ts | none
    return (x,rest)
  | _ => none

def construction : Reader Action
  | ⟨.word "class",_⟩ :: ts => do
    let (x,rest) ← binding ts
    if let ⟨.word "extends",_⟩ :: more := rest then
      let (parent,tail) ← binding more
      return ← subclass x parent tail
    baseClass x rest
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: ⟨.lp,_⟩ ::
    ⟨.word err,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
    ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (err == "TypeError" || err == "ReferenceError")
    let e ← Runtime.errorName err
    let (x,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← newCall ts | none
    return (.construct x (some e),← closeAssertion rest)
  | ts => do
    let (x,rest) ← newCall ts
    return (.construct x none,← terminate rest)

end Parse

end JsProof.Test262.ModuleNamespace
