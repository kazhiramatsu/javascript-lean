import Test262TemporalConstructorEventsCheck

/-!
On any heap with the constructor and its prototype installed, the
converted inputs allocate the requested branded payload and initialize
the Script binding. A concrete heap witnesses the premises.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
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
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)

structure Context (r : Realm) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root "PlainDateTime" r.ctor
  second : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype .dateTime)
  callable : r.calls r.ctor = true

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ v i, Evaluation p v ∧ Context r w ∧ New r w p.input i t ∧ Ready r t .dateTime i ∧
    Bound strict "dateTime" (.object i) ∧ t.internal i = some v ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S}, Context r w → ∃ t, Executed strict r p w t

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,ev⟩ := evaluated ok
  intro S r w ctx
  obtain ⟨i,t,make,state⟩ := w.created r.prototype (v := v) ev.valid.2.2.2
  have eq : v.family = Family.dateTime := ev.result.family
  have recv : Ready r t .dateTime i :=
    ⟨v,state.2.2.2.1,eq,state.1,by rw [← eq]; exact state.2.2.1⟩
  exact ⟨_,v,i,ev,ctx,⟨v,ev.source,ev.valid,make,state⟩,recv,bound _ _ _,
    state.2.2.2.1,state.2.2.2.2.2.2⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Context r w ∧ Executed strict r p w t := by
  let site : Site := ⟨.dateTime,.withFields⟩
  have live := TemporalInvalid.Example.live site
  have ctx : Context TemporalInvalid.Example.realm (TemporalInvalid.Example.world site) :=
    ⟨live.first,live.second,rfl⟩
  obtain ⟨t,run⟩ := h ctx
  exact ⟨_,_,_,ctx,run⟩

end JsProof.Test262.TemporalConstructorEvents
