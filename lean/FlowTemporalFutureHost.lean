import FlowTemporalFuturePost

/-!
Host independence follows from membership in this calendar inventory,
not from a single engine's installed calendars. An arbitrary calendar
argument outside that inventory is deliberately excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : TemporalFuture.Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


variable {other : CalendarId.Host}

theorem failure_host (mem : x ∈ calendars) (h : Failure env f op x w item args) :
    Failure other f op x w item args := by
  cases h with
  | name eq _ => exact .name eq (bare _ mem)
  | annotation c m z _ => exact .annotation c m z (annotated _ mem _)
  | fields c m got _ => exact .fields c m got (bare _ mem)
  | position eq ix valid _ => exact .position eq ix valid (bare _ mem)

theorem call_host (mem : x ∈ calendars) (h : Call strict env r p i x trial w t) :
    Call strict other r p i x trial w t := by
  obtain ⟨lookup,args,u,v,got,entered,no,caught⟩ := h
  exact ⟨lookup,args,u,v,got,entered,failure_host mem no,caught⟩

theorem series_host (mem : x ∈ calendars)
    (h : TemporalInfinity.Series (Call strict env r p i x) (fun _ _ _ => True) w k trials t) :
    TemporalInfinity.Series (Call strict other r p i x) (fun _ _ _ => True) w k trials t := by
  induction h with
  | done => exact .done
  | next yes one _ ih => exact .next yes (call_host mem one) ih

theorem loop_host (subset : ∀ x ∈ xs, x ∈ calendars)
    (h : Walk (Body strict env r p i) j n w k xs t) :
    Walk (Body strict other r p i) j n w k xs t := by
  induction h with
  | done len => exact .done len
  | next len lt read step _ ih =>
    exact .next len lt read (series_host (subset _ (.head _)) step)
      (ih fun _ mem => subset _ (.tail _ mem))

theorem executed_host (h : Executed strict env r p w t) : Executed strict other r p w t := by
  obtain ⟨j,i,u,z,arr,made,ctx,steps,ext⟩ := h
  exact ⟨j,i,u,z,arr,made,ctx,loop_host (fun _ h => h) steps,ext⟩

end JsProof.Test262.TemporalFutureComposition
