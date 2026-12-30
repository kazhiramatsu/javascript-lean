import Test262TemporalFieldEventsReceiver

/-!
Verify both paths. The first call runs the option reads from the
field trace and allocates a result. The second resolves the same
method again, replays the complete field prefix from a cleared log,
then raises a fresh TypeError before any continuation of the options
gate could read an option.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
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

variable {S : Type} {w u m t : World S} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {p : Program} {id : ObjectId} {h : Handlers} {v : Payload}

def Call (strict : Bool) (r : Realm) (p : Program) (id : ObjectId) (w : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧ r.calls r.fn = true ∧
  (p.update = true → MemberLookup r p.site w id ∧ ∀ args, Enters p.site w id args)

theorem called (strict : Bool) (live : Global r e p.site w)
    (a : Available r h w p.family id p.instanceArg) :
    Call strict r p id w := by
  refine ⟨live.site.resolved strict,live.site.callable,?_⟩
  cases p with
  | mk f arg fields opts early later keep xs =>
    cases a with
    | factory => intro bad; cases bad
    | update _ eq recv => exact fun _ => recv.lookup eq live.site

def Trace (p : Program) :=
  ∃ plan args values, Options.readOrder (kind p.update) p.family = some plan ∧
    TemporalBagEvents.run p.fields (accesses p.family p.update) [] = some (args,p.early) ∧
    TemporalBagEvents.run p.options (TemporalDisplayEvents.reads plan) p.early =
      some (values,p.early ++ p.later) ∧
    TemporalBagEvents.run p.options (TemporalDisplayEvents.reads plan) [] = some (values,p.later)

def Fresh (r : Realm) (v : Payload) (w : World S) (j : ObjectId) (t : World S) :=
  w.create r.prototype v = some (j,t) ∧ w.Created r.prototype v j t

def First (strict : Bool) (r : Realm) (p : Program) (id : ObjectId) (v : Payload)
    (w : World S) (j : ObjectId) (t : World S) :=
  Call strict r p id w ∧ Trace p ∧ Fresh r v w j t ∧
    (p.keep = true → Bound strict "result" (.object j)) ∧ (p.update = true → id ≠ j)

theorem distinct (a : Available r h w p.family id p.instanceArg) {j}
    (hit : w.heap.node j = none) : p.update = true → id ≠ j := by
  cases p with
  | mk f arg fields opts early later keep xs =>
    cases a with
    | factory => intro bad; cases bad
    | update _ _ recv =>
      intro _ eq
      rw [← eq,recv.1] at hit
      cases hit

theorem first (strict : Bool) (live : Global r e p.site w)
    (a : Available r h w p.family id p.instanceArg) (ok : Evaluation p v) :
    ∃ j t, First strict r p id v w j t ∧ w.extendsHeap t := by
  obtain ⟨j,t,make,state⟩ := w.created r.prototype (v := v) ok.result.valid.2
  exact ⟨j,t,⟨called strict live a,combined ok.prefixLog ok.opts,⟨make,state⟩,
    fun _ => bound _ _ _,distinct (p := p) a state.2.1⟩,state.2.2.2.2.2.2⟩

def Retry (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (id : ObjectId) (w t : World S) :=
  Call strict r p id w ∧
  (∃ args, TemporalBagEvents.run p.fields (accesses p.family p.update) [] = some (args,p.early)) ∧
  TemporalBagEvents.RejectedNull w ∧ Caught r e w t .type

theorem retry (strict : Bool) (live : Global r e p.site w)
    (a : Available r h w p.family id p.instanceArg) (ok : Evaluation p v) :
    ∃ t, Retry strict r e p id w t ∧ w.extendsHeap t := by
  obtain ⟨t,fault,grow⟩ := TemporalTypes.caught live .type
  exact ⟨t,⟨called strict live a,⟨_,ok.prefixLog.actual []⟩,(Options.type_gate _).mp rfl,fault⟩,grow⟩

end JsProof.Test262.TemporalFieldEvents
