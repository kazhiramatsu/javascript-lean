import Test262ModuleDeferredObserve
import Test262ModuleSourceExport

/-!
One importer, a module throwing an object literal and, optionally, a
forwarding module. An ordinary dynamic import can execute the target
before or after creation of the deferred namespace. Read all statements
including both catch clauses and the identity assertion. The two
requested properties need not refer to the same export.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleFailure
open Values

structure Literal where
  field : String
  message : Text
  deriving Repr, DecidableEq

inductive Origin where
  | twice (request key : String)
  | early (request dynamic : String)
  | late (dynamic wrapper : String)
  deriving Repr, DecidableEq

structure Entry where
  origin : Origin
  expected : Literal
  key : String
  deriving Repr

structure Forwarder where
  target : String
  deriving Repr

structure Program where
  root : String
  entry : Entry
  owner : String
  thrown : Literal
  bridge : Option (String × Forwarder)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleDeferredGraph.Read (edges access)
open ModuleSourceRealm.Read (same ending)
open Modules (File)

def literal : Reader Literal
  | ⟨.lc,_⟩ :: ⟨.word x,_⟩ :: ⟨.colon,_⟩ :: ⟨.str v,_⟩ :: ⟨.rc,_⟩ :: ts => do
    guard (x != "__proto__")
    return (⟨x,v⟩,ts)
  | _ => none

def effect : Tokens → Option Literal
  | ⟨.word "throw",_⟩ :: h@⟨_,false⟩ :: ts => do
    let (e,t) ← literal (h::ts)
    guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
    return e
  | _ => none

def incoming : Reader String := fun ts => do
  let ([.deferred x "ns"],t) ← edges (ts.length + 1) ts | none
  return (x,t)

def wrapper (ts : Tokens) : Option Forwarder := do
  let (x,t) ← incoming ts
  let [] ← take [.word "export",.lc,.word "ns",.rc,.semi] t | none
  return ⟨x⟩

def request (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.str raw,_⟩ :: ⟨.rp,_⟩ :: t ← take [.word "await",.word "import",.lp] ts | none
  let x ← Modules.Parse.ascii raw
  guard (Modules.fileFormat x == some .javascript)
  return (x,t)

def caught (dest : String) (ts : Tokens) : Option (String × Tokens) := do
  let (("ns",k),t) ← access (← take [.word "try",.lc] ts) | none
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word dest,.eq,.word "e",.rc,.semi] t
  return (k,t)

def compare (a : Origin) (e : Literal) (ts : Tokens) : Option Entry := do
  let (k,t) ← caught "err2" ts
  let t ← ending (← take (same ++ [.word "err1",.comma,.word "err2"]) t)
  match a with
  | .twice .. => guard t.isEmpty
  | _ =>
    let [] ← take [.rc,.rp,.semi] t | none
    pure ()
  return ⟨a,e,k⟩

def sync (x : String) (ts : Tokens) : Option Entry := do
  let (k,t) ← caught "err1" ts
  let (e,t) ← literal (← take [.word "assert",.dot,.word "deepEqual",.lp,.word "err1",.comma] t)
  compare (.twice x k) e (← ending t)

-- Both the async arrow and the callback use the restricted production
-- with no LineTerminator before the arrow.
def start : Tokens → Option Tokens
  | ⟨.word "asyncTest",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "async",_⟩ :: ⟨.lp,false⟩ ::
      ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ts => some ts
  | _ => none

def dynamic (outer : Option String) (ts : Tokens) : Option Entry := do
  let (x,t) ← request (← take [.word "let",.word "err1",.semi] (← start ts))
  let ⟨.arrow,false⟩ :: t ← take [.dot,.word "catch",.lp,.lp,.word "e",.rp] t | none
  let t ← take [.lc,.word "err1",.eq,.word "e",.rc,.rp,.semi] t
  let (("err1",field),t) ← access (← take same t) | none
  let ⟨.comma,_⟩ :: ⟨.str v,_⟩ :: t := t | none
  let t ← ending t
  let (a,t) ← match outer with
    | some name => some (Origin.early name x,t)
    | none => do
      let (y,t) ← request (← take [.word "const",.lc,.word "ns",.rc,.eq] t)
      pure (Origin.late x y,← take [.semi] t)
  compare a ⟨field,v⟩ (← take [.word "let",.word "err2",.semi] t)

def entry (ts : Tokens) : Option Entry := do
  if let some (x,t) := incoming ts then
    if let some u := take [.word "let",.word "err1",.comma,.word "err2",.semi] t then
      return ← sync x u
    return ← dynamic (some x) t
  dynamic none ts

open ModuleSourceBinding.Read (parse Parsed parsed)

def decode : List File → Option Program
  | [r,d] => do return ⟨r.name,← parse entry r,d.name,← parse effect d,none⟩
  | [r,f,d] => do
    return ⟨r.name,← parse entry r,d.name,← parse effect d,some (f.name,← parse wrapper f)⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | direct : Parsed entry r a → Parsed effect d e → Reads [r,d] ⟨r.name,a,d.name,e,none⟩
  | through : Parsed entry r a → Parsed effect d e → Parsed wrapper f b →
      Reads [r,f,d] ⟨r.name,a,d.name,e,some (f.name,b)⟩

theorem decoded {files p} (ok : decode files = some p) : Reads files p := by
  unfold decode at ok
  split at ok
  · obtain ⟨_,root,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,body,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .direct (parsed root) (parsed body)
  · obtain ⟨_,root,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,body,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,forward,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .through (parsed root) (parsed body) (parsed forward)
  · contradiction

end Read
end JsProof.Test262.ModuleFailure
