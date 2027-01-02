import JModelSeriesData
import JModelIteratorFinalEvent

/-!
Replay the checked request and all observations. Resume ignores the supplied value, but saving the result and preserving the current state are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
open IteratorRelease (event)
open IteratorObserved (ask_iff error_iff checked)
open GeneratorMeta (guarded)

theorem event_iff : Edge true ops i j s e z ↔ event ops i j s e = some z := by
  cases e with
  | request q arg save =>
    constructor
    · rintro ⟨k,t,ran,rfl⟩
      rw [event,(ask_iff _).mp ran]
      rfl
    · intro ok
      obtain ⟨⟨tag,t⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
      cases tag with
      | normal v =>
        cases v with
        | object k => cases last; exact ⟨k,t,(ask_iff _).mpr ran,rfl⟩
        | _ => cases last
      | _ => cases last
  | error custom =>
    constructor
    · rintro ⟨out,ran,seen,rfl⟩
      rw [event,(ask_iff []).mp ran]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [error_iff.mp seen]
      rfl
    · intro ok
      obtain ⟨out,ran,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,seen,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact ⟨out,(ask_iff []).mpr ran,error_iff.mpr (guarded seen),rfl⟩
  | result v =>
    constructor
    · rintro ⟨k,was,seen,rfl⟩
      rw [event,was]
      dsimp only
      rw [checked.mp seen]
      rfl
    · intro ok
      rw [event] at ok
      cases was : s.saved with
      | none => rw [was] at ok; cases ok
      | some k =>
        rw [was] at ok
        obtain ⟨_,seen,last⟩ := Assign.bind_some_iff.mp ok
        cases last
        exact ⟨k,was,checked.mpr (guarded seen),rfl⟩
  | field r =>
    constructor
    · rintro ⟨seen,rfl⟩
      rw [event,read_checked.mp seen]
      rfl
    · intro ok
      obtain ⟨_,seen,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact ⟨read_checked.mpr (guarded seen),rfl⟩

theorem trace_iff :
    IteratorRelease.Trace ops i j s events z ↔ Series.Path (Edge false ops i j) s events z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons first rest => exact ⟨_,edge_iff.mpr first,rest⟩
    · exact fun ⟨_,first,rest⟩ => .cons (edge_iff.mp first) rest

theorem trace_checked :
    Series.Path (Edge true ops i j) s events z ↔ IteratorRelease.trace ops i j s events = some z := by
  induction events generalizing s with
  | nil => rw [Series.empty,IteratorRelease.trace,Option.some.injEq]
  | cons e events ih =>
    rw [Series.cons,IteratorRelease.trace]
    exact (exists_congr fun _ => and_congr event_iff ih).trans Assign.bind_some_iff.symm

theorem same_history (path : Series.Path (Edge true ops i j) s events z) :
    Series.Path (Edge false ops i j) s events z := by
  induction events generalizing s with
  | nil => exact Series.empty.mpr (Series.empty.mp path)
  | cons e events ih =>
    obtain ⟨t,first,rest⟩ := Series.cons.mp path
    exact Series.cons.mpr ⟨t,project first,ih rest⟩

end JsProof.JSCert.Registered.IteratorFinalizers
