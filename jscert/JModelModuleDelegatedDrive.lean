import JModelModuleDelegatedPull

/-!
Declaration installs the generator without opening a cursor. A later
invocation must use its actual name and a fresh iterator slot. Only
the next instruction can consume an element or dispatch to the host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DelegatedDrive
open Test262.DynamicYieldStar
open DelegatedPull (serve Code advance advance_iff)
open Flow (Runs plain)
variable {α : Type} {host : Host α} {s t : α} {g k : Global}

def command : Instruction → Code α Unit
  | .declare d => .read fun (g,s) =>
    if g.function.isNone then .write ({g with function := some d},s) (.done ())
    else .blocked "duplicate declaration"
  | .invoke name => .read fun (g,s) =>
    match g.function with
    | none => .blocked "no function"
    | some d =>
      if name = d.binding then
        if g.iterator.isNone then
          .write ({g with iterator := some (.active true d.items)},s) (.done ())
        else .blocked "iterator already created"
      else .blocked "name mismatch"
  | .next => .read fun (g,_) =>
    match g.iterator with
    | none => .blocked "iterator not created"
    | some cursor => (advance cursor).bind fun (_,next) =>
      .read fun (_,t) => .write ({g with iterator := some next},t) (.done ())

theorem install_iff (d : Declaration) :
    Runs (plain (serve host)) (command (.declare d)) (g,s) () (k,t) ↔
    step host g s (.declare d) = some (k,t) := by
  rw [command,Runs.read_iff,step]
  dsimp only
  cases g.function with
  | none =>
    exact ⟨fun h => congrArg some (Runs.done_iff.mp (Runs.write_iff.mp h)).2,
          fun h => Runs.write_iff.mpr (Runs.done_iff.mpr ⟨rfl,Option.some.inj h⟩)⟩
  | some => exact ⟨fun h => (by cases h),fun h => nomatch h⟩

theorem invoke_iff (name : String) :
    Runs (plain (serve host)) (command (.invoke name)) (g,s) () (k,t) ↔
    step host g s (.invoke name) = some (k,t) := by
  rw [command,Runs.read_iff,step]
  dsimp only
  cases g.function with
  | none => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | some d =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,guard]
    by_cases same : name = d.binding
    · rw [ite_eq_left same,ite_eq_left same]
      cases g.iterator with
      | some => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
      | none =>
        exact ⟨fun h => congrArg some (Runs.done_iff.mp (Runs.write_iff.mp h)).2,
          fun h => Runs.write_iff.mpr (Runs.done_iff.mpr ⟨rfl,Option.some.inj h⟩)⟩
    · rw [ite_eq_right same,ite_eq_right same]
      exact ⟨fun h => (by cases h),fun h => nomatch h⟩

theorem next_iff :
    Runs (plain (serve host)) (command .next) (g,s) () (k,t) ↔
    step host g s .next = some (k,t) := by
  rw [command,Runs.read_iff,step]
  dsimp only
  cases g.iterator with
  | none => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | some cursor =>
    rw [Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨v,it⟩,⟨u,w⟩,ran,last⟩
      obtain ⟨_,seen⟩ := advance_iff.mp ran
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at last
      exact Objects.Assign.bind_some_iff.mpr ⟨_,seen,congrArg some last.2⟩
    · intro h
      obtain ⟨⟨v,it,w⟩,seen,last⟩ := Objects.Assign.bind_some_iff.mp h
      refine ⟨(v,it),(g,w),advance_iff.mpr ⟨rfl,seen⟩,?_⟩
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff]
      exact ⟨rfl,Option.some.inj last⟩

theorem command_iff {op : Instruction} :
    Runs (plain (serve host)) (command op) (g,s) () (k,t) ↔ step host g s op = some (k,t) := by
  cases op with
  | declare d => exact install_iff d
  | invoke name => exact invoke_iff name
  | next => exact next_iff

end JsProof.JSCert.Registered.DelegatedDrive
