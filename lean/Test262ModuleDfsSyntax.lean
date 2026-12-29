import Test262ModuleCache
import Test262ModuleImportReaction
import Test262ModuleOrderSyntax

/-!
A synchronous component with an internal import() request. A pair
of exported functions share an order log on one hoisted function
object. A checker subscribes to the returned import promise in the
requesting module. Neither function uses the dynamic receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.ModuleDfs
open Values
open Modules (File)

structure Root where
  deps : List String
  length : Nat
  first : Text
  second : Text
  deriving Repr

structure Child where
  parent : String
  check : Option String
  value : Text
  deriving Repr

structure Program where
  name : String
  root : Root
  children : List (String × Child)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (same ending)
open ModuleCoordination.Read (fromShared specifier)
open ModuleSourceBinding.Read (parse Parsed parsed)

def order : List Lexeme := [.word "evaluated",.dot,.word "order"]

def functionHead (method param : String) : List Lexeme :=
  [.word "export",.word "function",.word method,.lp,.word param,.rp,.lc]

def record (ts : Tokens) : Option Tokens := do
  let t ← take (functionHead "evaluated" "name" ++ [.word "if",.lp,.bang] ++ order ++ [.rp,.lc]) ts
  let t ← take (order ++ [.eq,.lb,.rb,.semi,.rc]) t
  take (order ++ [.dot,.word "push",.lp,.word "name",.rp,.semi,.rc]) t

def atIndex (index : Nat) : Reader Text := fun ts => do
  let ⟨.str s,_⟩ :: t ← take (same ++ order ++ [.lb,.number index,.rb,.comma]) ts | none
  return (s,← ending t)

def root (ts : Tokens) : Option Root := do
  let (deps,t) ← ModuleSchedule.Read.imports (ts.length+1) ts
  let t ← take (functionHead "check" "promise" ++ [.word "promise"]) (← record t)
  let t ← ModuleOrder.Read.thenArrow t
  let ⟨.number n,_⟩ :: t ← take ([.lc] ++ same ++ order ++ [.dot,.word "length",.comma]) t | none
  let (a,t) ← atIndex 0 (← ending t)
  let (b,t) ← atIndex 1 t
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi,.rc] t | none
  return ⟨deps,n,a,b⟩

def child (ts : Tokens) : Option Child := do
  let header : Option (String × Option String × Tokens) := if let some (parent,t) := fromShared ["evaluated","check"] ts then do
    let (target,t) ← specifier (← take [.word "check",.lp,.word "import",.lp] t)
    return (parent,some target,← take [.rp,.rp,.semi] t)
  else do
    let (parent,t) ← fromShared ["evaluated"] ts
    return (parent,none,t)
  let (parent,request,t) ← header
  let ⟨.str v,_⟩ :: t ← take [.word "evaluated",.lp] t | none
  let [] ← take [.rp,.semi] t | none
  return ⟨parent,request,v⟩

def children : List File → Option (List (String × Child))
  | [] => some []
  | f::fs => do
    let b ← parse child f
    return (f.name,b) :: (← children fs)

inductive Bodies : List File → List (String × Child) → Prop where
  | nil : Bodies [] []
  | cons : Parsed child f b → Bodies fs bs → Bodies (f::fs) ((f.name,b)::bs)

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
    let r ← parse root f
    return ⟨f.name,r,← children fs⟩

inductive Reads : List File → Program → Prop where
  | graph : Parsed root f r → Bodies fs bs → Reads (f::fs) ⟨f.name,r,bs⟩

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
end JsProof.Test262.ModuleDfs
