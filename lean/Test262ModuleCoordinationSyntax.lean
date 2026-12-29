import Test262ModuleSync
import Test262ModuleCoordinationQueue

/-!
Syntax for a closed four-capability protocol. The imported capability
names describe their roles. The locations of all modules, deferred
binding, exported field, observed slots and values come from source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleCoordination
open Values
open Modules (File)

structure Observations where
  initial : Text
  suspended : Text
  completed : Text
  expected : Datum
  deriving Repr, DecidableEq

structure Root where
  shared : String
  start : String
  assertions : Observations
  deriving Repr

structure Binding where
  key : String
  value : Datum
  deriving Repr

structure Producer where
  shared : String
  observer : String
  binding : Option Binding
  deriving Repr

structure Bridge where
  target : String
  localName : String
  binding : Binding
  deriving Repr

structure Watches where
  shared : String
  imports : List String
  target : String
  localName : String
  key : String
  initial : Text
  suspended : Text
  completed : Text
  deriving Repr

structure Program where
  entry : String
  root : Root
  start : String
  producer : Producer
  observer : String
  watches : Watches
  shared : String
  bridge : Option (String × Bridge)
  deriving Repr

def callers := ["resolveFirst","resolveThird","second"]
def reactions := ["first","third","resolveSecond","rejectDone","resolveDone"]
def alternate := ["first","third","rejectDone","resolveDone","resolveSecond"]

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take sameLine)
open ModuleLive.Parse (literal binding)
open ModuleSourceRealm.Read (ending)
open ModuleSync.Read (field)
open ModuleDeferredGraph.Read (edge localName)

def specifier : Reader String := fun ts => do
  let ⟨.str s,_⟩ :: t := ts | none
  let name ← Modules.Parse.ascii s
  guard (Modules.fileFormat name == some .javascript)
  return (name,t)

def names : List String → List Lexeme
  | [] => []
  | [k] => [.word k]
  | k::ks => .word k :: .comma :: names ks

def fromShared (keys : List String) : Reader String := fun ts => do
  let (name,t) ← specifier (← take ([.word "import",.lc] ++ names keys ++ [.rc,.word "from"]) ts)
  return (name,← take [.semi] t)

def side : Reader String := fun ts => do
  let (name,t) ← specifier (← take [.word "import"] ts)
  return (name,← ModuleLive.Parse.terminate t)

def errorAssertion : Reader Text := fun ts => do
  let (k,t) ← field (← take [.word "assert",.lp] ts)
  return (k,← ending (← take [.word "instanceof",.word "TypeError"] t))

def root (ts : Tokens) : Option Root := do
  let (shared,t) ← fromShared ["done"] ts
  let (start,t) ← side t
  let t ← take [.word "asyncTest",.lp,.word "async"] t
  guard (sameLine t)
  let t ← take [.lp,.rp] t
  guard (sameLine t)
  let t ← take [.arrow,.lc,.word "await",.word "done",.semi] t
  let (a,t) ← errorAssertion t
  let (b,t) ← errorAssertion t
  let (c,t) ← field (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (v,t) ← literal (← take [.comma] t)
  let [] ← take [.rc,.rp,.semi] (← ending t) | none
  return ⟨shared,start,⟨a,b,c,v⟩⟩

def exported (ts : Tokens) : Option Binding := do
  let (x,t) ← binding (← take [.word "export",.word "let"] ts)
  guard (localName x && x != "then")
  let (v,t) ← literal (← take [.eq] t)
  let [] ← take [.semi] t | none
  return ⟨x,v⟩

def producer (ts : Tokens) : Option Producer := do
  let (shared,t) ← fromShared callers ts
  let (observer,t) ← side t
  let t ← take [.word "await",.word "Promise",.dot,.word "resolve",.lp,.rp,.semi,
      .word "resolveFirst",.lp,.rp,.semi,.word "await",.word "second",.semi,
      .word "resolveThird",.lp,.rp,.semi] t
  if t.isEmpty then return ⟨shared,observer,none⟩
  return ⟨shared,observer,some (← exported t)⟩

def deferred : Reader (String × String) := fun ts => do
  let (.deferred target n,t) ← edge (← take [.word "import"] ts) | none
  return ((target,n),t)

def bridge (ts : Tokens) : Option Bridge := do
  let ((target,n),t) ← deferred ts
  return ⟨target,n,← exported t⟩

def arrow (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take [.arrow] ts

def capability (k resolve reject : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "export",.word "let",.word resolve,.comma,.word reject,.semi,
      .word "export",.word "const",.word k,.eq,.word "new",.word "Promise",.lp,
      .lp,.word "r",.comma,.word "j",.rp] ts
  take [.lp,.word resolve,.eq,.word "r",.comma,.word reject,.eq,.word "j",.rp,.rp,.semi]
    (← arrow t)

def shared (ts : Tokens) : Option Unit := do
  let t ← capability "done" "resolveDone" "rejectDone" ts
  let t ← capability "first" "resolveFirst" "rejectFirst" t
  let t ← capability "second" "resolveSecond" "rejectSecond" t
  let [] ← capability "third" "resolveThird" "rejectThird" t | none
  return ()

end Read
end JsProof.Test262.ModuleCoordination
