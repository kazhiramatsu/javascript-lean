import FlowClassExecReplace

/-! Relate the installation procedure, its relational view, and the
    complete updated realm including both callback and getter registries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

def update (b : Change A) : Plan (Handler A) :=
  (heapCell.embed resolve).bind fun _ => replacePlan b

theorem update_iff :
    Runs machine (update b) r y u ↔ Installed r b y ∧ u = y.realm := by
  rw [update,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,head,tail⟩
    obtain ⟨t,read,rfl⟩ := heapCell.frame.mp head
    obtain ⟨modified,last⟩ := replacement.mp tail
    exact ⟨⟨t,resolve_iff.mp read,modified⟩,last⟩
  rintro ⟨⟨t,read,modified⟩,last⟩
  exact ⟨(),_,heapCell.frame.mpr ⟨t,resolve_iff.mpr read,rfl⟩,replacement.mpr ⟨modified,last⟩⟩

theorem installed_iff : install r b = some y ↔ Installed r b y := by
  refine ⟨installed,?_⟩
  rintro ⟨t,read,modified⟩
  rw [install,prototype_iff.mpr read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases modified with
  | accessor defn =>
    have eq := (Flow.Linear.Commands.exact_run (StringFlags.FlagFlow.define_effect ..)).mp
      (StringFlags.FlagFlow.define_plan_iff.mpr defn)
    rw [replace,eq]
    rfl
  | assign alloc _ write =>
    rw [replace]
    dsimp only at alloc ⊢
    rw [alloc]
    dsimp only
    rw [Objects.set_iff.mp write]
    rfl

end JsProof.Test262.RegExpActions.ActionFlow
