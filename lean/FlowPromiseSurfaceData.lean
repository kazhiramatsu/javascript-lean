import FlowPromiseSurfaceSpecies
import FlowSeries
import Test262PromiseSurfaceSteps

/-! Writable probes restore the original property before deleting it.
The same heap is passed to the next probe in source order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def valueTest (s : World) (i : ObjectId) (k : Key) (v : V) (w : Bool) : Code Store Unit :=
  inWorld s (GeneratorMetaComposition.writer i k v w)

theorem value_eq (s : World) (i : ObjectId) (k : Key) (v : V) (w : Bool) (h : Store) :
    store (valueTest s i k v w) h = GeneratorMeta.writeCheck h i k v w := by
  apply projected
  intro t eq
  rw [GeneratorMetaComposition.writer_eq,eq]

def dataTest (s : World) (i : ObjectId) (k : Key) (spec : Spec) : Code Store Unit :=
  .read fun h => fetch (h.node i) fun o =>
    match o.own k with
    | some (.data old w e true) => insist (visible k e && spec.matches old w e)
        ((valueTest s i k old w).bind fun _ => erase s i k)
    | _ => .blocked "expected configurable data"

theorem data_eq (s : World) (i : ObjectId) (k : Key) (spec : Spec) (h : Store) :
    store (dataTest s i k spec) h = data h i k spec := by
  rw [dataTest,store_read,store_fetch,data]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases o.own k with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data old w e c =>
        cases c with
        | false => rfl
        | true =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          cases (visible k e && spec.matches old w e) with
          | false => rfl
          | true =>
            rw [insist,ite_eq_left rfl,store_then,value_eq]
            cases GeneratorMeta.writeCheck h i k old w with
            | none => rfl
            | some => exact erase_eq ..

def probe (s : Start) : Probe → Code Store Unit
  | .data base k x => fetch (base.id s) fun i => dataTest s.world i k x
  | .accessor test => removeGetter s.world test

theorem probe_eq (s : Start) (q : Probe) (h : Store) : store (probe s q) h = q.run s h := by
  cases q with
  | accessor => exact getter_eq ..
  | data base k x =>
    rw [probe,store_fetch,Probe.run]
    cases base.id s with
    | none => rfl
    | some => exact data_eq ..

def Probes (s : Start) (h : Store) (qs : List Probe) (t : Store) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile (probe s) qs) h)
    (Flow.VM.start (.done ()) t)

theorem probes_iff (s : Start) (h : Store) (qs : List Probe) (t : Store) :
    Probes s h qs t ↔ Steps s h qs t := by
  rw [Probes,store_trace,← steps_iff]
  suffices store (Flow.Series.compile (probe s) qs) h = run s h qs by rw [this]
  induction qs generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [Flow.Series.compile,store_then,probe_eq,run]
    cases q.run s h with
    | none => rfl
    | some u => exact ih u

theorem append (s : Start) (h : Store) (qs rs : List Probe) (t : Store) :
    Probes s h (qs ++ rs) t ↔ ∃ u, Probes s h qs u ∧ Probes s u rs t :=
  Flow.Series.trace_append

end JsProof.Test262.PromiseSurfaceComposition
