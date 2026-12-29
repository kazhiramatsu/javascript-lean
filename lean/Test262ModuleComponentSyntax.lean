import Test262ModuleCoordination

/-!
Two dynamic entries overlap. One starts a two-member cycle and waits
on a shared capability. The other imports a deferred consumer before
the module that releases that capability. Module names, local aliases,
observed property and every event come from the files.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleComponent
open Values

structure Root where
  shared : String
  first : String
  second : String
  expected : List Datum
  deriving Repr, Lean.ToExpr

structure Suspend where
  shared : String
  dep : String
  before : Datum
  after : Datum
  deriving Repr, Lean.ToExpr

structure Append where
  dep : String
  event : Datum
  deriving Repr, Lean.ToExpr

structure Join where
  left : String
  right : String
  event : Datum
  deriving Repr, Lean.ToExpr

structure Consumer where
  dep : String
  name : String
  key : String
  before : Datum
  after : Datum
  deriving Repr, Lean.ToExpr

structure Source (α : Type) where
  name : String
  code : α
  deriving Repr

structure Program where
  root : Source Root
  starter : Source Suspend
  member : Source Append
  join : Source Join
  leaf : Source Append
  middle : Source Consumer
  release : Source Append
  shared : String
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleCoordination.Read (fromShared deferred side specifier)
open ModuleDeferredGraph.Read (localName push step)
open ModuleLive.Parse (binding)

def request : Reader (String × String) := fun ts => do
  let (x,t) ← binding (← take [.word "const"] ts)
  guard (localName x && x != "aStarted")
  let (name,t) ← specifier (← take [.eq,.word "import",.lp] t)
  return ((x,name),← take [.rp,.semi] t)

def root (ts : Tokens) : Option Root := do
  let (s,t) ← fromShared ["aStarted"] ts
  let ((x,a),t) ← request t
  let ((y,c),t) ← request (← take [.word "await",.word "aStarted",.dot,.word "promise",.semi] t)
  guard (x != y)
  let t ← take [.word "await",.word "Promise",.dot,.word "all",.lp,.lb,
    .word x,.comma,.word y,.rb,.rp,.semi] t
  let (.compare xs,t) ← step t | none
  let [] ← take [.word "$DONE",.lp,.rp,.semi] t | none
  return ⟨s,a,c,xs⟩

def resolve (k : String) := [Lexeme.word k,.dot,.word "resolve",.lp,.rp,.semi]

def starter (ts : Tokens) : Option Suspend := do
  let (s,t) ← fromShared ["blocker","aStarted"] ts
  let (d,t) ← side t
  let (a,t) ← push t
  let (b,[]) ← push (← take (resolve "aStarted" ++
    [.word "await",.word "blocker",.dot,.word "promise",.semi]) t) | none
  return ⟨s,d,a,b⟩

def append (ts : Tokens) : Option Append := do
  let (d,t) ← side ts
  let (v,[]) ← push t | none
  return ⟨d,v⟩

def join (ts : Tokens) : Option Join := do
  let (a,t) ← side ts
  let (b,t) ← side t
  let (v,[]) ← push t | none
  return ⟨a,b,v⟩

def middle (ts : Tokens) : Option Consumer := do
  let ((d,n),t) ← deferred ts
  let (a,t) ← push t
  let ⟨.word k,_⟩ :: t ← take [.word n,.dot] t | none
  guard ((ModuleDeferred.mapped (.name k)).isSome)
  let (b,[]) ← push (← take [.semi] t) | none
  return ⟨d,n,k,a,b⟩

def release (ts : Tokens) : Option Append := do
  let (d,t) ← fromShared ["blocker"] ts
  let (v,t) ← push t
  let [] ← take (resolve "blocker") t | none
  return ⟨d,v⟩

def capability (name : String) :=
  [Lexeme.word "export",.word "const",.word name,.eq,.word "Promise",.dot,
    .word "withResolvers",.lp,.rp,.semi]

def shared (ts : Tokens) : Option Unit := do
  let [] ← take (ModuleDeferred.Read.log ++ [.eq,.lb,.rb,.semi] ++
    capability "blocker" ++ capability "aStarted") ts | none
  return ()

end Read
end JsProof.Test262.ModuleComponent
