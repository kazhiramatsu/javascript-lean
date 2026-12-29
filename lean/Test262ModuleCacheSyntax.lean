import Test262ModuleCacheContinue
import Test262ModuleScheduleSyntax
import Test262LiveEval

/-!
A static dependency is evaluated before the entry requests a dynamic
module. The request can name that same dependency, or a new parent of
it. All dependency executions are effect-free except for initialization
of their own live bindings. The only possible export is named x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleCache
open Values
open Modules (File)

structure Body where
  deps : List String
  pause : Option Datum
  value : Option Datum
  deriving Repr

structure Client where
  first : String
  target : String
  expected : Option Datum
  deriving Repr

structure Program where
  name : String
  client : Client
  children : List (String × Body)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (ending same)
open ModuleCoordination.Read (specifier)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleLive.Parse (literal terminate)

def body (ts : Tokens) : Option Body := do
  let (deps,t) ← ModuleSchedule.Read.imports (ts.length+1) ts
  if t.isEmpty then return ⟨deps,none,none⟩
  let (v,t) ← literal (← take [.word "await"] t)
  let t ← terminate t
  if t.isEmpty then return ⟨deps,some v,none⟩
  let (x,t) ← literal (← take [.word "export",.word "let",.word "x",.eq] t)
  let [] ← terminate t | none
  return ⟨deps,some v,some x⟩

def client (ts : Tokens) : Option Client := do
  let (first,t) ← specifier (← take [.word "import"] ts)
  let t ← terminate t
  let bind := take [.word "const",.word "ns",.eq] t
  let (target,t) ← specifier (← take [.word "await",.word "import",.lp] (bind.getD t))
  let t ← terminate (← take [.rp] t)
  let done : List Runtime.Lexeme := [.word "$DONE",.lp,.rp,.semi]
  if bind.isSome then
    let (x,t) ← literal (← take (same ++ [.word "ns",.dot,.word "x",.comma]) t)
    let [] ← take done (← ending t) | none
    return ⟨first,target,some x⟩
  let [] ← take done t | none
  return ⟨first,target,none⟩

def children : List File → Option (List (String × Body))
  | [] => some []
  | f::fs => do
    let b ← parse body f
    return (f.name,b) :: (← children fs)

inductive Bodies : List File → List (String × Body) → Prop where
  | nil : Bodies [] []
  | cons : Parsed body f b → Bodies fs bs → Bodies (f::fs) ((f.name,b)::bs)

theorem bodies {fs bs} (ok : children fs = some bs) : Bodies fs bs := by
  induction fs generalizing bs with
  | nil => cases ok; exact .nil
  | cons f fs ih =>
    rw [children] at ok
    obtain ⟨b,h,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨tail,rest,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (parsed h) (ih rest)


def decode : List File → Option Program
  | [] => none
  | f::fs => do
    let r ← parse client f
    return ⟨f.name,r,← children fs⟩

inductive Reads : List File → Program → Prop where
  | graph : Parsed client f r → Bodies fs bs → Reads (f::fs) ⟨f.name,r,bs⟩

theorem decoded {fs p} (h : decode fs = some p) : Reads fs p := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rw [decode] at h
    obtain ⟨r,ok,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨bs,rest,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed ok) (bodies rest)

end Read
end JsProof.Test262.ModuleCache
