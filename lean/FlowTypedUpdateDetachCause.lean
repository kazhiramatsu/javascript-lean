import FlowTypedUpdateDetachCapture
import FlowTypedCallbackWriteDefine

/-! A successful conversion of the hooked object reaches a detached
state. No further element write can modify it. Define also needs a
valid live index before starting that conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateDetachComposition
open TypedArrayUpdateDetach
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {c : Layout} {s t : TypedArrayWrite.State Bool} {saved next : Option Descriptor}
open TypedArrayWrite (ElementWrite Converted)
variable {key : Key} {v : Values.Datum} {mark : Bool} {n : Values.Number}

theorem converted_off {d : Values.Datum}
    (cast : Converted (hook v mark) c s (.object 2) (.normal d,t)) : t = off s mark := by
  cases cast with
  | scalar raw _ =>
    change some (Objects.Completion.normal v,off s mark) = _ at raw
    cases raw
    rfl

theorem written (write : ElementWrite (hook v mark) c s n (.object 2) (.normal true,t)) :
    t = off s mark ∧ ∃ d, Converted (hook v mark) c s (.object 2) (.normal d,off s mark) := by
  obtain ⟨_,u,d,cast,_⟩ := TypedArrayWrite.successful write
  have eq := converted_off cast
  cases eq
  have same := (TypedArrayWrite.put_iff.mpr write).symm.trans
    (TypedArrayWrite.put_iff.mpr (TypedArrayWrite.after_detach cast rfl n))
  exact ⟨(Prod.mk.inj (Option.some.inj same)).2,d,cast⟩

theorem set_iff :
    Flow.Runs machine (TypedWriteComposition.indexed (hook v mark) c key (.object 2))
      s (.normal true) t ↔
    Caused c s (.conversion false key v mark true) none ∧ t = off s mark := by
  rw [← Flow.VM.execution_iff,TypedWriteComposition.indexed_iff]
  constructor
  · intro all
    obtain ⟨i,_,atKey⟩ := TypedArrayWrite.indexed_iff.mp (all (fun _ _ _ h => (.typeError,h)))
    have put := TypedArrayWrite.setAt_iff.mpr atKey
    rw [TypedArrayWrite.setAt,ite_eq_left rfl] at put
    obtain ⟨rfl,_,cast⟩ := written (TypedArrayWrite.put_iff.mp put)
    exact ⟨.set cast all,rfl⟩
  · rintro ⟨caused,rfl⟩
    cases caused with
    | set _ all => exact all

theorem define_iff :
    Flow.Runs machine (TypedWriteComposition.define (hook v mark) c key converting)
      s (.normal true) t ↔
    Caused c s (.conversion true key v mark true) none ∧ t = off s mark := by
  rw [← Flow.VM.execution_iff,TypedWriteComposition.define_iff]
  constructor
  · intro ok
    obtain ⟨i,tag,atKey⟩ := TypedArrayWrite.define_iff.mp ok
    cases atKey with
    | empty _ _ absent => cases absent
    | value valid _ found write =>
      change some (Objects.Value.object 2) = _ at found
      cases found
      obtain ⟨rfl,_,cast⟩ := written write
      exact ⟨.define tag valid cast ok,rfl⟩
  · rintro ⟨caused,rfl⟩
    cases caused with
    | define _ _ _ ran => exact ran

end JsProof.Test262.TypedArrayUpdateDetachComposition
