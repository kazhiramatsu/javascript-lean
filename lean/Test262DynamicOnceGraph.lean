import Test262DynamicOnceRead
import Test262DynamicOnceInterleave

/-!
The caller, filename and all requests are validated against the same raw input. Script re-entry as a Module requires a second full parse under the Module lexical goal. For an external dependency the shared global-module reader must produce exactly the declared action sequence, including both conditional throw sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open Modules (File)
open DynamicActive (capability)
open Objects.Assign (bind_some_iff)

inductive Parsed : Profile → Bool → List File → String → Client → Prop where
  | dependency {root dep : File} :
      scriptSource strict .dependency root.source = some p →
      root.name ≠ dep.name →
      ModuleGlobal.Read.unit dep = some ⟨dep.name,fixture p.property p.expected⟩ →
      Parsed .dependency strict [root,dep] dep.name p
  | moduleSelf {root : File} :
      moduleSource .moduleSelf root.source = some p →
      Parsed .moduleSelf strict [root] root.name p
  | scriptSelf {root : File} :
      scriptSource strict .scriptSelf root.source = some p →
      moduleSource .scriptSelf root.source = some p →
      Parsed .scriptSelf strict [root] root.name p

def read : Profile → List File → Option (String × Client)
  | .dependency,[root,dep] => do
    let p ← scriptSource false .dependency root.source
    guard (decide (root.name ≠ dep.name))
    guard (decide (ModuleGlobal.Read.unit dep = some ⟨dep.name,fixture p.property p.expected⟩))
    return (dep.name,p)
  | .moduleSelf,[root] => do
    let p ← moduleSource .moduleSelf root.source
    return (root.name,p)
  | .scriptSelf,[root] => do
    let p ← scriptSource false .scriptSelf root.source
    guard (decide (moduleSource .scriptSelf root.source = some p))
    return (root.name,p)
  | _,_ => none

theorem parsed {k files name p} (ok : read k files = some (name,p)) :
    ∀ strict, Parsed k strict files name p := by
  intro strict
  cases k with
  | dependency =>
    match files with
    | [] | [_] | _::_::_::_ => cases ok
    | [root,dep] =>
      rw [read] at ok
      obtain ⟨c,caller,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,ne,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,dependency,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .dependency (both caller strict) (of_decide_eq_true (DynamicArgument.guard_ok ne))
        (of_decide_eq_true (DynamicArgument.guard_ok dependency))
  | moduleSelf =>
    match files with
    | [] | _::_::_ => cases ok
    | [root] =>
      rw [read] at ok
      obtain ⟨c,caller,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .moduleSelf caller
  | scriptSelf =>
    match files with
    | [] | _::_::_ => cases ok
    | [root] =>
      rw [read] at ok
      obtain ⟨c,caller,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .scriptSelf (both caller strict)
        (of_decide_eq_true (DynamicArgument.guard_ok same))

theorem Parsed.fixture_read {root dep : File} {strict name p}
    (h : Parsed .dependency strict [root,dep] name p) :
    ∃ ts, ModuleGlobal.Scan.Scanned true (bytes dep.source) ts ∧
      ModuleGlobal.Read.actions ts.length ts = some (fixture p.property p.expected) := by
  cases h with
  | dependency _ _ raw => exact (ModuleGlobal.Read.full_source raw).2.2.2

theorem Parsed.dual {root : File} {strict name p}
    (h : Parsed .scriptSelf strict [root] name p) :
    (∃ ts, Runtime.Lex.Scanned true true (bytes root.source) ts ∧ parse .scriptSelf ts = some p) ∧
    (∃ ts, Runtime.Lex.Scanned false true (bytes root.source) ts ∧ parse .scriptSelf ts = some p) := by
  cases h with
  | scriptSelf s m => exact ⟨scriptRead s,moduleRead m⟩

def packet (p : Client) (i : Nat) : DynamicActive.Request := ⟨i,.literal p.path,p.path,[]⟩

theorem dispatch (p : Client) (s : DynamicActive.Batch) :
    capability (.literal p.path) ⟨false,false⟩ s =
      some (s.tasks.fresh,⟨s.tasks.alloc,s.requests ++ [packet p s.tasks.fresh]⟩) ∧
    s.tasks.alloc.lookup s.tasks.fresh = some (.pending []) :=
  ⟨DynamicActive.dispatched _ _ _,s.tasks.allocated⟩

def valid (k : Profile) (name : String) (p : Client) : Bool :=
  decide (Modules.fileFormat name = some .javascript) &&
    decide (Modules.Parse.ascii p.path = some name) && checkBody k name p

def check (k : Profile) (files : List File) : Bool :=
  (read k files).any fun pair => valid k pair.1 pair.2

end JsProof.Test262.DynamicOnce
