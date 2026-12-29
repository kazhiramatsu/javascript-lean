import Test262ModuleCache
import Test262ModuleImportValuesSyntax
import Test262ModuleOrderRead

/-!
Overlapping dynamic evaluations. A static setup module supplies a
fresh log and three separate Promise.withResolvers records. The entry
uses two start signals and awaits an independent import before starting
the second writer. The names of all modules and both log entries are
obtained from the source. The checker's expected array is independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.ModuleOverlap
open Values
open Modules (File)

structure Root where
  provider : String
  left : String
  middle : String
  right : String
  expected : List Datum
  deriving Repr, Lean.ToExpr

inductive Body where
  | setup
  | write (provider : String) (dependencies : List String) (label : Text)
  | block (provider : String)
  | pause (v : Datum)
  | signal (provider : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  name : String
  root : Root
  children : List (String × Body)
  deriving Repr, Lean.ToExpr

def keys := ["pB","pB_start","pE_start"]

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine)
open ModuleSourceRealm.Read (ending)
open ModuleCoordination.Read (fromShared)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleImportValues.Read (request)
open ModuleOrder.Read (thenArrow create)

def next (ts : Tokens) : Option Tokens := do
  take [.lc] (← thenArrow (← take [.rc,.rp] ts))

def ret (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  guard (sameLine t)
  return t

def root (ts : Tokens) : Option Root := do
  let (provider,t) ← fromShared ("logs"::keys) ts
  let (left,t) ← request (← take [.word "const",.word "pA",.eq] t)
  let t ← take [.semi,.word "let",.word "pD",.semi,.word "pB_start",.dot,.word "promise"] t
  let (middle,t) ← request (← ret (← take [.lc] (← thenArrow t)))
  let (right,t) ← request (← take [.word "pD",.eq] (← next (← take [.semi] t)))
  let t ← take [.word "pE_start",.dot,.word "promise",.semi] (← ret (← take [.semi] t))
  let t ← take [.word "pB",.dot,.word "resolve",.lp,.rp,.semi] (← next t)
  let t ← take [.word "Promise",.dot,.word "all",.lp,.lb,.word "pA",.comma,.word "pD",
    .rb,.rp,.semi] (← ret t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "logs",.comma,.lb] (← next t)
  let (expected,t) ← ModuleDeferredGraph.Read.array (t.length+1) t
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi] (← ending t) | none
  return ⟨provider,left,middle,right,expected⟩

def resolve (k : String) := take [.word k,.dot,.word "resolve",.lp,.rp,.semi]

def body (ts : Tokens) : Option Body := do
  if let some t := take [.word "export",.word "const",.word "logs",.eq,.lb,.rb,.semi] ts then
    let (a,t) ← create t
    let (b,t) ← create t
    let (c,[]) ← create t | none
    guard ([a,b,c] == keys)
    return .setup
  if let some t := take [.word "await"] ts then
    let (d,t) ← ModuleLive.Parse.literal t
    let [] ← ModuleLive.Parse.terminate t | none
    return .pause d
  if let some (provider,t) := fromShared ["logs"] ts then
    let (deps,t) ← ModuleSchedule.Read.imports (t.length+1) t
    let ⟨.str label,_⟩ :: t ← take [.word "logs",.dot,.word "push",.lp] t | none
    let [] ← take [.rp,.semi] t | none
    return .write provider deps label
  if let some (provider,t) := fromShared ["pB","pB_start"] ts then
    let [] ← take [.word "await",.word "pB",.dot,.word "promise",.semi] (← resolve "pB_start" t)
      | none
    return .block provider
  let (provider,t) ← fromShared ["pE_start"] ts
  let [] ← resolve "pE_start" t | none
  return .signal provider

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
end JsProof.Test262.ModuleOverlap
