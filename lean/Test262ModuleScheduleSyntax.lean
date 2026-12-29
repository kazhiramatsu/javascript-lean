import Test262ModuleTraversalRun
import Test262ModuleCoordinationSyntax

/-!
Side-effect requests and a shared log in a fresh realm. For these
modules every suspension operand is a literal and the log contains
only primitive strings. No body can schedule a competing user job.
Keep both sides of each await as separate execution segments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleSchedule
open Values
open Modules (File)
open ModuleAncestors (Names)

inductive Effect where
  | idle
  | clear
  | push (s : Text)
  | assign (s : Text)
  | append (s : Text)
  deriving Repr

structure Body where
  deps : Names
  first : Effect
  pause : Option (Datum × Effect) := none
  deriving Repr

inductive Expect where
  | text (s : Text)
  | array (xs : List Datum)
  deriving Repr

structure Root where
  deps : Names
  expected : Expect
  deriving Repr

structure Program where
  name : String
  root : Root
  children : List (String × Body)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (ending same)
open ModuleCoordination.Read (specifier)
open ModuleSourceBinding.Read (parse Parsed parsed)

def imports : Nat → Reader Names
  | 0,_ => none
  | n+1,⟨.word "import",_⟩ :: ts => do
    let (name,t) ← specifier ts
    let (tail,t) ← imports n (← ModuleLive.Parse.terminate t)
    return (name::tail,t)
  | _+1,ts => some ([],ts)

def slot (name : String) := [Lexeme.word "globalThis",.dot,.word name]

def effect : Reader Effect := fun ts => do
  if let some u := take (slot "logs") ts then
    if let some t := take [.eq,.lb,.rb,.semi] u then return (.clear,t)
    let ⟨.str text,_⟩ :: t ← take [.dot,.word "push",.lp] u | none
    return (.push text,← take [.rp,.semi] t)
  if let some u := take (slot "test262") ts then
    match u with
    | ⟨.eq,_⟩ :: ⟨.str text,_⟩ :: ⟨.semi,_⟩ :: t => return (.assign text,t)
    | ⟨.addEq,_⟩ :: ⟨.str text,_⟩ :: ⟨.semi,_⟩ :: t => return (.append text,t)
    | _ => none
  return (.idle,ts)

def body (ts : Tokens) : Option Body := do
  let (deps,t) ← imports (ts.length+1) ts
  let (first,t) ← effect t
  if t.isEmpty then return ⟨deps,first,none⟩
  let (v,t) ← ModuleLive.Parse.literal (← take [.word "await"] t)
  let (last,[]) ← effect (← take [.semi] t) | none
  return ⟨deps,first,some (v,last)⟩

def root (array : Bool) (ts : Tokens) : Option Root := do
  let (deps,t) ← imports (ts.length+1) ts
  if array then
    let t ← take ([.word "assert",.dot,.word "compareArray",.lp] ++ slot "logs" ++ [.comma,.lb]) t
    let (xs,t) ← ModuleDeferredGraph.Read.array (t.length+1) t
    let [] ← take [.word "$DONE",.lp,.rp,.semi] (← ending t) | none
    return ⟨deps,.array xs⟩
  let ⟨.str s,_⟩ :: t ← take (same ++ slot "test262" ++ [.comma]) t | none
  let [] ← ending t | none
  return ⟨deps,.text s⟩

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

def decode (array : Bool) : List File → Option Program
  | [] => none
  | f::fs => do
    let r ← parse (root array) f
    return ⟨f.name,r,← children fs⟩

inductive Reads (array : Bool) : List File → Program → Prop where
  | graph : Parsed (root array) f r → Bodies fs bs → Reads array (f::fs) ⟨f.name,r,bs⟩

theorem decoded {array fs p} (h : decode array fs = some p) : Reads array fs p := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rw [decode] at h
    obtain ⟨r,ok,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨bs,rest,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed ok) (bodies rest)

end Read
end JsProof.Test262.ModuleSchedule
