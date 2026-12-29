import Test262ModuleSyncReady
import Test262ModuleDeferredTrace

/-!
A first read from an evaluating module, a synchronous dependency or an
await continuation. Every recognized member goes through the export
path. A symbol-like read would not attempt synchronous evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSync
open Values
open ModuleDeferredGraph (Edge)

inductive Observation where
  | localThrow
  | caught (slot : Text) (before after : Bool) (snapshot : Option Text)
  deriving Repr

structure Main where
  edge : Edge
  observation : Observation
  deriving Repr

structure Probe where
  name : String
  target : String
  slot : Text
  snapshot : Option Text
  suspended : Bool
  deriving Repr

inductive Child where
  | read (edge : Edge) (p : Probe)
  | flag
  | forward (edges : List Edge)
  deriving Repr

def Child.edges : Child → List Edge
  | .read e _ => [e]
  | .flag => []
  | .forward es => es

structure Program where
  name : String
  root : Main
  children : List (String × Child)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleDeferredGraph.Read (edges access)
open ModuleSourceRealm.Read (ending)
open Modules (File)

def exported (x : String) (ts : Tokens) : Option Tokens := do
  let ((name,k),t) ← access ts
  guard (name == x && (ModuleDeferred.mapped (.name k)).isSome)
  return t

def readStatement (x : String) (ts : Tokens) := do take [.semi] (← exported x ts)

def field (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str key,_⟩ :: ⟨.rb,_⟩ :: t ← take [.word "globalThis",.lb] ts | none
  -- The observer uses fresh string properties containing a space,
  -- disjoint from the Boolean flag and the realm's inherited names.
  guard (key.contains 32)
  return (key,t)

def flag := [Lexeme.word "globalThis",.dot,.word "dep3evaluated"]

def observation (e : Edge) (ts : Tokens) : Option Observation := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .lp,.rp,.arrow] ts then
    let .deferred _ x := e | none
    let [] ← ending (← exported x t) | none
    return .localThrow
  let access := fun t => match e with
    | .deferred _ x => readStatement x t
    | _ => none
  let first := access ts
  let (slot,t) ← field (← take [.word "assert",.lp] (first.getD ts))
  let t ← ending (← take [.word "instanceof",.word "TypeError"] t)
  if let some u := take [.word "assert",.lp,.bang] t then
    let (k,u) ← field u
    let u ← take ([.word "assert",.lp,.bang] ++ flag) (← ending u)
    let [] ← ending u | none
    return .caught slot first.isSome false (some k)
  if t.isEmpty then return .caught slot first.isSome false none
  let [] ← take [.word "$DONE",.lp,.rp,.semi] (← access t) | none
  return .caught slot first.isSome true none

def root (ts : Tokens) : Option Main := do
  let ([e],t) ← edges (ts.length+1) ts | none
  return ⟨e,← observation e t⟩

def zero := [Lexeme.word "await",.word "Promise",.dot,.word "resolve",.lp,.number 0,.rp,.semi]

def probe (name target : String) (ts : Tokens) : Option Probe := do
  let suspend := take zero ts
  let clear := take (flag ++ [.eq,.word "false",.semi]) (suspend.getD ts)
  let ts := clear.getD (suspend.getD ts)
  let t ← readStatement name (← take [.word "try",.lc] ts)
  let (slot,t) ← field (← take [.rc,.word "catch",.lp,.word "error",.rp,.lc] t)
  let t ← take [.eq,.word "error",.semi,.rc] t
  if clear.isNone then
    guard t.isEmpty
    return ⟨name,target,slot,none,suspend.isSome⟩
  let (k,t) ← field t
  guard (k != slot)
  let [] ← take ([.eq] ++ flag ++ [.semi]) t | none
  return ⟨name,target,slot,some k,suspend.isSome⟩

def child (ts : Tokens) : Option Child := do
  if let some [] := take (flag ++ [.eq,.word "true",.semi]) ts then return .flag
  let (es,t) ← edges (ts.length+1) ts
  if let [e@(.deferred target x)] := es then return .read e (← probe x target t)
  guard (t.isEmpty && !es.isEmpty && es.all fun e => match e with
    | .eager _ => true | _ => false)
  return .forward es

open ModuleSourceBinding.Read (parse Parsed parsed)

def children : List File → Option (List (String × Child))
  | [] => some []
  | d::ds => do return (d.name,← parse child d)::(← children ds)

def decode : List File → Option Program
  | [] => none
  | r::ds => do return ⟨r.name,← parse root r,← children ds⟩

inductive ReadsAll : List File → List (String × Child) → Prop where
  | nil : ReadsAll [] []
  | cons : Parsed child f c → ReadsAll fs cs → ReadsAll (f::fs) ((f.name,c)::cs)

inductive Reads : List File → Program → Prop where
  | graph : Parsed root r h → ReadsAll ds cs → Reads (r::ds) ⟨r.name,h,cs⟩

theorem others {files cs} (ok : children files = some cs) : ReadsAll files cs := by
  induction files generalizing cs with
  | nil => cases ok; exact .nil
  | cons f fs ih =>
    unfold children at ok
    obtain ⟨_,first,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,more,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .cons (parsed first) (ih more)

theorem decoded {files p} (ok : decode files = some p) : Reads files p := by
  cases files with
  | nil => cases ok
  | cons f fs =>
    unfold decode at ok
    obtain ⟨_,first,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,more,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed first) (others more)

end Read
end JsProof.Test262.ModuleSync
