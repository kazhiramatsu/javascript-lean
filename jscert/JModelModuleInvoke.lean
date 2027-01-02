import JModelModuleInvokeRead
import JModelModuleInvokeCall
import FlowDynamicActiveGraph
import FlowDynamicActiveDelivery

/-!
The Script ends before the promise jobs. Its only cross-file obligation
is the response prepared from the actual request list by the file host.
Derive the allocation count, absence of observers and settlement for
every covering host order from the submitted requests themselves.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.InvokeFile
open Test262 Test262.DynamicInvoke
open DynamicActive (Batch Tasks)
open DynamicActiveComposition (Available Prepared Delivered)
open Flow (Runs System)
open Flow.Linear (machine)
open Test262.Runtime (Tokens)

variable {W Q R A B : Type} {sys : System W Q R} {s : W}
  {reader : System Tokens A B} {strict : Bool} {root dep : Modules.File}
  {files : List Modules.File} {ps : List Probe} {batch : Batch} {ids : List Nat}

def Balanced (b : Batch) := Quiet b.tasks ∧ b.requests.length = b.tasks.fresh

theorem processing (ps : List Probe) (h : Balanced batch) :
    Balanced (process batch ps) := by
  induction ps generalizing batch with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    refine ⟨h.1.allocate,?_⟩
    change (batch.requests ++ [_]).length = batch.tasks.fresh + 1
    rw [List.length_append,h.2]
    rfl

theorem after (ran : Runs machine (InvokeCall.series ps) ((),{}) ps.length ((),batch)) :
    Balanced batch ∧ batch.tasks.fresh = ps.length := by
  rw [Flow.Linear.runs_iff,InvokeCall.series_eq] at ran
  cases ran
  exact ⟨processing ps ⟨DynamicInvoke.start,rfl⟩,(count {} ps).trans (Nat.zero_add _)⟩

def Client (sys : System W Q R) (s : W) (reader : System Tokens A B)
    (strict : Bool) (root dep : Modules.File) (ps : List Probe) (batch : Batch) :=
  InvokeRead.Source sys s reader strict root.source ps ∧ Available root dep ∧
    Runs machine (InvokeCall.series ps) ((),{}) ps.length ((),batch) ∧
    Prepared (.file dep.name) batch.requests ((increasing batch.tasks.fresh).map reply)

theorem client_iff : Client sys s reader strict root dep ps batch ↔
    Completed strict root dep ps batch := by
  constructor
  · rintro ⟨src,graph,ran,matched⟩
    obtain ⟨⟨quiet,size⟩,calls⟩ := after ran
    exact ⟨InvokeRead.source_iff.mp src,DynamicActiveComposition.available_iff.mp graph,
      ((InvokeCall.series_iff strict).mp ran).2,calls,
      ⟨quiet,size,DynamicActiveComposition.prepared_iff.mp matched⟩,quiet.complete⟩
  · intro h
    exact ⟨InvokeRead.source_iff.mpr h.code,DynamicActiveComposition.available_iff.mpr h.graph,
      (InvokeCall.series_iff strict).mpr ⟨rfl,h.script⟩,
      DynamicActiveComposition.prepared_iff.mpr h.effects.matchFiles⟩

def GraphObservation (sys : System W Q R) (s : W) (reader : System Tokens A B) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root dep ps b, files = [root,dep] ∧ Client sys s reader strict root dep ps b

theorem file (sys : System W Q R) (s : W) (reader : System Tokens A B) :
    DynamicInvoke.Pass strict files ↔ GraphObservation sys s reader strict files := by
  unfold GraphObservation
  constructor
  · rintro ⟨root,dep,ps,b,rfl,h⟩
    exact ⟨root,dep,ps,b,rfl,client_iff.mpr h⟩
  · rintro ⟨root,dep,ps,b,rfl,h⟩
    exact ⟨root,dep,ps,b,rfl,client_iff.mp h⟩

theorem every_order (h : Client sys s reader strict root dep ps batch)
    (order : Covers batch.tasks ids) :
    ps ≠ [] ∧ batch.requests.length = ps.length ∧
    ∃ t, Delivered batch.tasks (ids.map reply) t ∧ t.fresh = ps.length ∧
      t.queue = [] ∧ t.unhandled = [] ∧
      ∀ i < ps.length, t.lookup i = some (.settled answer) := by
  obtain ⟨⟨quiet,size⟩,calls⟩ := after h.2.2.1
  obtain ⟨t,ran,fresh,empty,none,all⟩ := quiet.complete ids order
  exact ⟨h.1.1,size.trans calls,t,DynamicActiveComposition.delivered_iff.mpr ran,
    fresh.trans calls,empty,none,fun i lt => all i (by rw [fresh,calls]; exact lt)⟩

end JsProof.JSCert.Registered.InvokeFile
