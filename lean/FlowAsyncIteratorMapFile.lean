import FlowAsyncIteratorMapJobs
import FlowTraceFile
import Test262AsyncIteratorMap

/-! Counted callbacks and array identity assertions use a single
processor. Both profile selection and lexical mode are preserved. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorMapComposition
open AsyncIteratorMap
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)

def Trace (p : AsyncIteratorMap.Program) (t : World) : Prop :=
  FromSyncComposition.Selected (fun s => FromAssertionComposition.handles (ops s))
    (prepare p) (initial p) (launch p) (valid p) 128 t

theorem trace_iff (p : AsyncIteratorMap.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.selected_iff,launch_eq]; rfl

theorem Trace.count {p : AsyncIteratorMap.Program} {t : World} {n : Nat}
    (run : Trace p t) (target : p.check = .count n) :
    (state t).count = n :=
  ((trace_iff _ _).mp run).count target

theorem Trace.identity {p : AsyncIteratorMap.Program} {t : World} (run : Trace p t)
    (target : p.check = .identity) :
    ∃ o id, (state t).ready.heap.node (state t).ready.target = some o ∧
      o.own (indexKey 0) = some (.fresh (.object prom)) ∧ prom ≠ source ∧
      (state t).saved = some id ∧ result t id = some contained :=
  ((trace_iff _ _).mp run).encoded target

def Response (kind : Profile) (p : AsyncIteratorMap.Program) (t : World) :=
  p.profile = kind ∧ Trace p t

theorem check_iff {kind : Profile} {p : AsyncIteratorMap.Program} :
    verify kind p = true ↔ ∃ t, Response kind p t := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,AsyncIteratorMap.check_iff]
  constructor
  · rintro ⟨h,t,proof⟩; exact ⟨t,h,(trace_iff p t).mpr proof⟩
  · rintro ⟨t,h,proof⟩; exact ⟨h,t,(trace_iff p t).mp proof⟩

def Pass (kind : Profile) := TraceFile.Pass lexAll parse (Response kind)

theorem pass_iff {kind : Profile} {strict : Bool} {effective : String} :
    Pass kind strict effective ↔ AsyncIteratorMap.Pass kind strict effective :=
  TraceFile.transport fun p t => and_congr_right fun _ => trace_iff p t

theorem passBoth {src header body : String} {ts : Tokens}
    {p : AsyncIteratorMap.Program} {kind : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify kind p = true) (strict : Bool) :
    Pass kind strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorMapComposition
