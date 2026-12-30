import Test262TemporalZonedEventsCall

/-!
Derive an actual result and a final heap for every admitted realm.
Each invocation preserves the lookup path, instance slot and earlier
objects. Include a concrete witness for both modes of execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)
open TemporalFieldEvents (Resolved present)
open TemporalBuiltin (PrototypeSlot ValueSlot)

variable {S : Type} {r : Realm} {w t : World S} {s : Action} {log : Events} {p : Program}

theorem execute (strict : Bool) (c : Context r s w) (h : Result log s) :
    ∃ answer t, Run strict r w log s answer t ∧ w.extendsHeap t := by
  cases h with
  | compare both first second _ =>
    obtain ⟨u,left,wu⟩ := allocate r w first.valid.2
    obtain ⟨t,right,ut⟩ := allocate r u second.valid.2
    exact ⟨_,t,.compare both first left second right,World.append wu ut⟩
  | equals input seen other _ =>
    obtain ⟨u,enter,wu⟩ := receive strict "instance" c rfl input
    obtain ⟨t,value,ut⟩ := allocate r u other.valid.2
    exact ⟨_,t,.equals enter seen other value,World.append wu ut⟩
  | transition input seen dir noChange =>
    obtain ⟨t,enter,wt⟩ := receive strict "zdt" c rfl input
    exact ⟨_,t,.transition enter seen dir noChange,wt⟩
  | round input seen exactTime =>
    obtain ⟨u,enter,wu⟩ := receive strict "instance" c rfl input
    obtain ⟨t,⟨j,fresh⟩,ut⟩ := allocate r u exactTime.valid
    exact ⟨_,t,.round enter seen exactTime fresh,World.append wu ut⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  p.call.target.Listed ∧ TemporalBuiltin.Resolved strict w.heap r.root r.fn p.call.target ∧
    Result p.log p.call ∧ (∃ answer, Run strict r w p.log p.call answer t) ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S}, Context r p.call w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r w c
  obtain ⟨listed,semantics⟩ := evaluated ok
  obtain ⟨v,t,run,grow⟩ := execute strict c semantics
  exact ⟨t,listed,c.resolved strict,semantics,⟨v,run⟩,grow⟩

theorem realized {strict} (ok : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Context r p.call w ∧ Executed strict r p w t := by
  have c := Example.live p.call
  obtain ⟨t,run⟩ := ok c
  exact ⟨_,_,t,c,run⟩

end JsProof.Test262.TemporalZonedEvents
