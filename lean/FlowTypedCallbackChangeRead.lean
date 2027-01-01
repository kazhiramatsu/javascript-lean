import FlowTypedCallbackWriteIndexed
import Test262TypedCallbackChangeTape
import FlowSeries

/-! A callback read classifies its key against the current view. The
result comes from the backing image at this instant, with no ordinary
prototype fallback, including after detachment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {i : Nat} {v : V} {step : Step} {xs ys : List Step}

def probe (c : Layout) (i : Nat) : Code (TypedArrayWrite.State S) V :=
  Flow.Linear.fetch (TypedArrayUpdate.numeric (indexKey i)) fun n =>
    .read fun s =>
      Flow.Linear.fetch (TypedArrayIndex.observed .read ((c.snapshot s).descriptor n)) .done

theorem probe_iff :
    Flow.VM.Trace expansion (start (probe c i) s) (start (.done v) t) ↔
    ReadAt c s i v ∧ s = t := by
  rw [Flow.Linear.trace_iff,probe,Flow.Linear.lookup]
  constructor
  · intro run
    obtain ⟨n,route,rest⟩ := Objects.Assign.bind_some_iff.mp run
    rw [effect,Flow.Linear.lookup] at rest
    obtain ⟨x,found,eq⟩ := Objects.Assign.bind_some_iff.mp rest
    cases eq
    have numeric := TypedArrayUpdate.numeric_iff.mp route
    exact ⟨⟨n,numeric,found,TypedArrayIndex.no_lookup numeric _⟩,rfl⟩
  · rintro ⟨⟨n,route,found,_⟩,rfl⟩
    rw [TypedArrayUpdate.numeric_iff.mpr route]
    dsimp only [Option.bind,Bind.bind]
    rw [effect,Flow.Linear.lookup,found]
    rfl

def command (c : Layout) : Step → Code (TypedArrayWrite.State S) Unit
  | .read i d => (probe c i).bind fun actual =>
      Flow.Linear.require (actual = .primitive d) (.done ())
  | .set i d =>
    (TypedWriteComposition.indexed TypedArrayUpdate.abrupt c (indexKey i) (.primitive d)).bind
      fun completion => Flow.Linear.require (completion = .normal true) (.done ())
  | .length n => .read fun s =>
      Flow.Linear.require ((c.record s).length.getD 0 = n) (.done ())
  | .detach => .read fun s =>
      Flow.Linear.require ((c.record s).length.isSome = true)
        (.write {s with capacity := .detached} (.done ()))

theorem command_iff : Flow.Runs machine (command c step) s () t ↔ Moves c s step t := by
  cases step with
  | read i d =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨x,u,ran,rest⟩
      obtain ⟨rfl,last⟩ := Flow.Linear.require_iff.mp rest
      cases last
      obtain ⟨read,rfl⟩ := probe_iff.mp (Flow.VM.execution_iff.mpr ran)
      exact .read read
    · intro moved
      cases moved with
      | read read =>
        exact ⟨_,_,Flow.VM.execution_iff.mp (probe_iff.mpr ⟨read,rfl⟩),
          Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
  | set i d =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨x,u,ran,rest⟩
      obtain ⟨rfl,last⟩ := Flow.Linear.require_iff.mp rest
      cases last
      exact .write (TypedWriteComposition.indexed_iff.mp (Flow.VM.execution_iff.mpr ran))
    · intro moved
      cases moved with
      | write hit =>
        exact ⟨_,_,Flow.VM.execution_iff.mp (TypedWriteComposition.indexed_iff.mpr hit),
          Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
  | length n =>
    rw [command,Flow.Runs.read_iff,Flow.Linear.require_iff,Flow.Runs.done_iff]
    constructor
    · rintro ⟨size,_,rfl⟩; exact .length size
    · intro moved; cases moved with | length size => exact ⟨size,rfl,rfl⟩
  | detach =>
    rw [command,Flow.Runs.read_iff,Flow.Linear.require_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
    constructor
    · rintro ⟨live,_,rfl⟩; exact .detach live
    · intro moved; cases moved with | detach live => exact ⟨live,rfl,rfl⟩

end JsProof.Test262.TypedCallbackChangeComposition
