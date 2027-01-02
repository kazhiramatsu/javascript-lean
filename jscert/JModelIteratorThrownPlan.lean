import JModelIteratorThrownTrace

/-!
Realize the exact constructor and data-read policy directly from the executable checker, retaining the exact final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorObserved (begin_iff ask_iff data_iff)

theorem run_iff : Trace true p u ↔ IteratorInnerThrow.run p = some u := by
  constructor
  · rintro ⟨l,h,j,t,e,made,began,before,asked,valid,which,after⟩
    rw [IteratorInnerThrow.run,layout_iff.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [begin_iff.mp began]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [inspect_iff.mp before,show (guard (true = true) : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [show (context l p).hooks = hooks l p from rfl,(ask_iff []).mp asked]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [valid,data_iff.mp which,inspect_iff.mp after]
    rw [decide_eq_true rfl]
    rfl
  · intro ok
    unfold IteratorInnerThrow.run at ok
    obtain ⟨⟨l,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,t⟩,began,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨tag,b⟩,asked,rest⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | throwValue value =>
      cases value with
      | object err =>
        obtain ⟨_,seen,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨valid,which⟩ := Bool.and_eq_true_iff.mp (guarded seen)
        obtain ⟨_,after,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact ⟨l,h,j,t,err,layout_iff.mpr made,begin_iff.mpr began,
          inspect_iff.mpr (guarded before),(ask_iff []).mpr asked,valid,
          data_iff.mpr (of_decide_eq_true which),inspect_iff.mpr (guarded after)⟩
      | _ => cases rest
    | _ => cases rest

def Plan (fixed : Bool) (p : IteratorInnerThrow.Program) := ∃ u, Trace fixed p u

theorem original_iff : IteratorInnerThrow.Verified p ↔ Plan false p :=
  exists_congr fun _ => checked.symm

theorem check_iff : Plan true p ↔ IteratorInnerThrow.check p = true := by
  constructor
  · rintro ⟨u,ok⟩
    rw [IteratorInnerThrow.check,run_iff.mp ok]
    rfl
  · unfold IteratorInnerThrow.check
    cases got : IteratorInnerThrow.run p with
    | none => intro bad; cases bad
    | some u => exact fun _ => ⟨u,run_iff.mpr got⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  obtain ⟨u,trace⟩ := ok
  exact ⟨u,project trace⟩

end JsProof.JSCert.Registered.IteratorThrown
