import FlowDynamicDormantPhase
import FlowDynamicSourceTrace

/-!
Compare declaration and direct evaluation at the same source specifier.
The observer records entry and request of a host promise. Actual delivery
of the rejection is a separate witness from the source-phase VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDormantComposition
open DynamicDormant (Env Request Phase Place Closure Command Host initial environment prelude)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicSourceComposition (Journal stage expected Stage)
open ModuleDynamic (Argument Cause)

structure Probe where
  journal : Journal := {}
  failure : Option Cause := none

def observe (id : Nat) : Host Probe
  | .source text,x => do
    let path ← Modules.Parse.ascii text
    let ((_,cause),journal) ← effect (DynamicSourceComposition.issue .literal (.string path)) x.journal
    return (id,⟨journal,some cause⟩)
  | _,_ => none

def negative (path : String) : Probe :=
  ⟨expected .literal (.string path),some .noSource⟩

theorem source_call {text : Values.Text} {path : String}
    (read : Modules.Parse.ascii text = some path) (id : Nat) :
    observe id (.source text) {} = some (id,negative path) := by
  rw [observe,read]; rfl

theorem compare {strict : Bool} {p : DynamicDormant.Program} {text : Values.Text}
    {path : String} (code : Normal strict p) (expression : p.body = .source text)
    (read : Modules.Parse.ascii text = some path) (id : Nat) :
    Trace (observe id) (p.code strict) (initial strict,{}) (p.final strict,{}) ∧
    (p.final strict).entered = [] ∧
    Trace (observe id) (prelude strict p.duplicate ++ [.evaluate p.body]) (initial strict,{})
      ({environment strict p.duplicate with completion := some (.promise id),entered := [p.body]},
        negative path) ∧
    stage ({} : Probe).journal = .dormant ∧ stage (negative path).journal = .requested ∧
    (negative path).failure = some .noSource := by
  refine ⟨code.run _ _,code.dormant,(direct strict p.duplicate p.body).mpr ⟨id,?_,rfl⟩,rfl,rfl,rfl⟩
  rw [expression]
  exact source_call read id

theorem distinct {strict : Bool} {p : DynamicDormant.Program} {s : DynamicSource.Script}
    {c : Cause} {early : Bool} {first jobs last}
    (code : Normal strict p) (ran : DynamicSourceComposition.Trace s c early first jobs last)
    (id : Nat) {env : Env} {x : Probe}
    (saved : Trace (observe id) (p.code strict) (initial strict,{}) (env,x)) :
    env.entered = [] ∧ x.failure = none ∧
    stage x.journal ≠ stage (expected s.operand s.program.argument) ∧
    last.assertions = [(c.reason,true)] := by
  cases saved.unique (code.run (observe id) {})
  exact ⟨code.dormant,rfl,Ne.symm ran.entered,ran.effects.2.1⟩

end JsProof.Test262.DynamicDormantComposition
