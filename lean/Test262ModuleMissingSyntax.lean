import Test262ModuleFailureSyntax

/-!
An async script imports a module that requests a deferred namespace.
That target has its own bare import. A successful path would execute a
write in the importer and fail the test. The catch path verifies the
original Boolean and returns before the sentinel throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleMissing
open Modules (File)

structure Write where
  target : String
  binding : String
  field : String
  deriving Repr

structure Root where
  request : String
  field : String
  assertion : String
  deriving Repr

structure Program where
  name : String
  root : Root
  main : String
  guarded : Write
  target : String
  request : String
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleFailure.Read (request start)
open ModuleSourceRealm.Read (same ending)
open ModuleDeferredGraph.Read (edges)
open ModuleSourceBinding.Read (parse Parsed parsed)

def slot : Reader String
  | ⟨.word "globalThis",_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: rest => do
    -- This property is absent in the pristine realm and is not a
    -- declaration or host binding. The host checks absence separately.
    guard (key == "evaluated")
    return (key,rest)
  | _ => none

def entry (ts : Tokens) : Option Root := do
  let (k,t) ← slot (← start ts)
  let (x,t) ← request (← take [.eq,.word "false",.semi,.word "try",.lc] t)
  let (y,t) ← slot (← take ([.semi,.rc,.word "catch",.lc] ++ same) t)
  let t ← ending (← take [.comma,.word "false"] t)
  let ⟨.word "new",false⟩ :: t ← take [.word "return",.semi,.rc,.word "throw"] t | none
  let ⟨.str _,_⟩ :: t ← take [.word "Error",.lp] t | none
  let [] ← take [.rp,.semi,.rc,.rp] t | none
  return ⟨x,k,y⟩

def guarded (ts : Tokens) : Option Write := do
  let ([.deferred x alias],t) ← edges (ts.length+1) ts | none
  let (k,t) ← slot t
  let [] ← take [.eq,.word "true",.semi] t | none
  return ⟨x,alias,k⟩

def child (ts : Tokens) : Option String := do
  let ([.eager x],[]) ← edges (ts.length+1) ts | none
  return x

def decode : List File → Option Program
  | [r,a,b] => do
    return ⟨r.name,← parse entry r,a.name,← parse guarded a,b.name,← parse child b⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | graph : Parsed entry r h → Parsed guarded a w → Parsed child b x →
    Reads [r,a,b] ⟨r.name,h,a.name,w,b.name,x⟩

theorem decoded {files p} (ok : decode files = some p) : Reads files p := by
  unfold decode at ok
  split at ok
  · obtain ⟨_,root,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,mid,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,last,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed root) (parsed mid) (parsed last)
  · contradiction

end Read
end JsProof.Test262.ModuleMissing
