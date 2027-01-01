import FlowTemporalFutureHost

/-!
Store the newly allocated calendar array, construct the optional
receiver, then loop on that actual array. Context and growth follow
from the initial hypotheses, without post-state inputs.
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


open TemporalTypesComposition (array array_iff)

def compile (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (p : TemporalFuture.Program) : Code S Unit :=
  (array r (calendars.map text)).bind fun j =>
  (setup r p.binding).bind fun i =>
    calendarLoop strict global env r p i j calendars.length 0 calendars

theorem context (ok : Checked p) (live : Live r p w)
    (made : Setup r w p.binding i u) : Context r p i u := by
  obtain ⟨j,z,entered,ctx,_⟩ := TemporalFuture.setup live ok
  have test : Trace (setup r p.binding) w j z := trace_iff.mpr (setup_iff.mpr entered)
  obtain ⟨rfl,rfl⟩ := TemporalWorld.unique test (trace_iff.mpr (setup_iff.mpr made))
  exact ctx

theorem execution_iff (ok : Checked p) (live : Live r p w) :
    Trace (compile strict global env r p) w () t ↔ Executed strict env r p w t := by
  rw [trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨j,u,first,tail⟩
    have made := array_iff.mp first
    obtain ⟨i,z,built,rest⟩ := Runs.bind_iff.mp tail
    have entered := setup_iff.mp built
    have steps := loop_iff.mp rest
    have arr := array_growth made
    exact ⟨j,i,u,z,made,entered,context ok (live.preserved arr.extendsHeap) entered,steps,
      (add (add arr (setup_growth entered)) (loop_growth steps)).extendsHeap⟩
  · rintro ⟨j,i,u,z,arr,made,_,steps,_⟩
    exact ⟨j,u,array_iff.mpr arr,Runs.bind (setup_iff.mpr made) (loop_iff.mpr steps)⟩

theorem projection (ok : Checked p) (live : Live r p w)
    (ran : Trace (compile strict global env r p) w () t) :
    Executed strict env r p w t ∧ Growth w t (allocations p) 0 :=
  let actual := (execution_iff ok live).mp ran
  ⟨actual,post actual⟩

theorem same_output {other : CalendarId.Host} {g : Object}
    (ok : Checked p) (live : Live r p w)
    (ran : Trace (compile strict global env r p) w () t) :
    Trace (compile strict g other r p) w () t :=
  (execution_iff ok live).mpr (executed_host ((execution_iff ok live).mp ran))

theorem unique {other : CalendarId.Host} (ok : Checked p) (live : Live r p w)
    (one : Executed strict env r p w t) (two : Executed strict other r p w u) : t = u := by
  have trace := (execution_iff (global:={}) ok live).mpr one
  exact (TemporalWorld.unique trace ((execution_iff ok live).mpr (executed_host two))).2

end JsProof.Test262.TemporalFutureComposition
