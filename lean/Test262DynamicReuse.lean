import Test262DynamicReuseRead
import Test262DynamicReuseFresh
import Test262DynamicReuseObserve

/-!
A Script observes either the distinct promises directly or the common fulfilled namespace. A Module also observes the live static import binding. Script and Module inputs have separate entry points and strictness is only injected for a Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse
open Modules (File)
open Objects.Assign (bind_some_iff)

inductive Kind where
  | identity
  | sameNamespace
  deriving Repr

def Kind.reader : Kind → Read.Reader
  | .identity => Read.fresh
  | .sameNamespace => Read.pair .script

def Published (g : Goal) (root path : String) (m : Cache) :=
  ∀ reverse together, ∃ p r, Reused g root path m reverse together p r

def Kind.Observation (path : String) (p : Paths) (root : String) (m : Cache) : Kind → Prop
  | .identity => Distinguished path p
  | .sameNamespace => Published .script root path m

def check (k : Kind) : List File → Bool
  | [root,dep] => match Read.script k.reader root.source with
    | none => false
    | some p => p.matchName dep.name && (load .script root.name dep).isSome
  | _ => false

structure Completed (strict : Bool) (k : Kind) (root dep : File) (p : Paths) (m : Cache) : Prop where
  raw : Read.ScriptBody k.reader strict root.source p
  graph : Loaded .script root.name dep m
  requests : Issued dep.name p
  asserts : k.Observation dep.name p root.name m

def Pass (k : Kind) (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧ Completed strict k root dep p m

theorem cacheOf {c : Option Cache} (ok : c.isSome = true) : ∃ m, c = some m := by
  cases c with
  | none => cases ok
  | some m => exact ⟨m,rfl⟩

theorem sound {k files} (ok : check k files = true) : ∀ strict, Pass k strict files := by
  intro strict
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [check] at ok
    cases read : Read.script k.reader root.source with
    | none => rw [read] at ok; cases ok
    | some p =>
      rw [read] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨m,step⟩ := cacheOf ok.2
      have sent := issued ok.1
      have linked := loaded step
      refine ⟨root,dep,p,m,rfl,Read.scriptParsed read strict,linked,sent,?_⟩
      cases k with
      | identity => exact sent.distinguished
      | sameNamespace => exact reused linked

def moduleCheck : List File → Bool
  | [root,dep] => match Read.moduleRead dep.name root.source with
    | none => false
    | some (x,p) => p.matchName dep.name && (load (.imported x) root.name dep).isSome
  | _ => false

structure ModuleCompleted (root dep : File) (x : String) (p : Paths) (m : Cache) : Prop where
  raw : Read.ModuleBody root.source dep.name x p
  graph : Loaded (.imported x) root.name dep m
  requests : Issued dep.name p
  asserts : Published (.imported x) root.name dep.name m

def ModulePass (files : List File) : Prop :=
  ∃ root dep x p m, files = [root,dep] ∧ ModuleCompleted root dep x p m

theorem moduleSound {files} (ok : moduleCheck files = true) : ModulePass files := by
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [moduleCheck] at ok
    cases read : Read.moduleRead dep.name root.source with
    | none => rw [read] at ok; cases ok
    | some pair =>
      obtain ⟨x,p⟩ := pair
      rw [read] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨m,step⟩ := cacheOf ok.2
      have linked := loaded step
      exact ⟨root,dep,x,p,m,rfl,Read.moduleParsed read,linked,issued ok.1,reused linked⟩

theorem ModuleCompleted.shared {root dep x p m} (h : ModuleCompleted root dep x p m) :
    ModuleLive.get m.slots ⟨root.name,x⟩ =
      ModuleLive.get m.slots ⟨dep.name,ModuleLive.namespaceKey⟩ ∧
    ∀ reverse together, ∃ p' r, Reused (.imported x) root.name dep.name m reverse together p' r ∧
      r.notices = [ModuleDynamic.returned] ∧ r.state.queue = [] ∧ r.state.unhandled = [] := by
  refine ⟨h.graph.same,?_⟩
  intro reverse together
  obtain ⟨p',r,facts⟩ := h.asserts reverse together
  exact ⟨p',r,facts,facts.success,facts.received.empty,facts.received.quiet⟩

end JsProof.Test262.DynamicReuse
