import FlowIntrinsicVerifyFrozen
import FlowIntrinsicVerifyObserve

/-!
The helper consumes the same heap used to resolve the arguments.
Its Set is the helper's non-strict operation even in a strict caller.
The code is independent of how surrounding property requests expand,
so a continuation can use its own table and callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicVerifyComposition
open Objects IntrinsicVerify IntrinsicPlans
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {r : Layout S} {p : IntrinsicVerify.Program} {s : Site}
  {h t u : Heap S} {i : ObjectId} {k : Key} {v x : V}
  {target : Target} {call : Calls S}

abbrev Expansion (S : Type) := Flow.Expansion (Heap S) PropertyComposition.Invocation Unit
variable {e : Expansion S} {sys : Flow.System (Heap S) PropertyComposition.Invocation Unit}
  {next : PropertyComposition.Code S}

def helper (call : Calls S) (r : Layout S) (s : Site) : PropertyComposition.Code S :=
  if s.configurable then
    PropertyComposition.probe call r.holder r.attr (s.slot.raw r.value) s.slot.trial s.writable
  else
    IntrinsicProbe.frozen call r.holder r.attr (s.slot.raw r.value) s.slot.trial

theorem helper_iff : Runs sys (helper call r s) r.heap () t ↔ ProbedAt r s call t := by
  rw [helper,ProbedAt]
  cases s.configurable with
  | true => exact PropertyComposition.probe_iff
  | false => exact IntrinsicProbe.frozen_iff

def program (call : Calls S) (r : Layout S) (p : IntrinsicVerify.Program) (s : Site) :
    PropertyComposition.Code S :=
  PropertyComposition.seq (IntrinsicProbe.bridge.lift id (prelude r p s)) (helper call r s)

def Executes (e : Expansion S) (op : PropertyComposition.Code S) (h t : Heap S) :=
  Flow.VM.Trace e (Flow.VM.start op h) (Flow.VM.start (.done ()) t)

theorem append_iff {first : PropertyComposition.Code S} :
    Executes e (PropertyComposition.seq first next) h t ↔
      ∃ u, Executes e first h u ∧ Executes e next u t := by
  unfold Executes
  rw [Flow.VM.execution_iff,PropertyComposition.seq_iff]
  exact exists_congr fun _ => and_congr Flow.VM.execution_iff.symm Flow.VM.execution_iff.symm

def Run (e : Expansion S) (call : Calls S) (r : Layout S) (p : IntrinsicVerify.Program)
    (s : Site) (t : Heap S) :=
  Executes e (program call r p s) r.heap t

theorem trace_iff (ok : Approved p s) (ready : Prepared r p s) :
    Run e call r p s t ↔ Observed r p s ∧ ProbedAt r s call t := by
  unfold Run Executes program
  rw [Flow.VM.execution_iff,PropertyComposition.seq_iff]
  constructor
  · rintro ⟨mid,first,last⟩
    obtain ⟨obs,eq⟩ := (prelude_checked ok ready).mp (IntrinsicProbe.embed_iff.mp first)
    subst mid
    exact ⟨obs,helper_iff.mp last⟩
  · rintro ⟨obs,result⟩
    exact ⟨_,IntrinsicProbe.embed_iff.mpr ((prelude_checked ok ready).mpr ⟨obs,rfl⟩),
      helper_iff.mpr result⟩

theorem appended (ok : Approved p s) (ready : Prepared r p s) :
    Executes e (PropertyComposition.seq (program call r p s) next) r.heap u ↔
      Observed r p s ∧ ∃ t, ProbedAt r s call t ∧ Executes e next t u := by
  rw [append_iff]
  constructor
  · rintro ⟨t,first,last⟩
    obtain ⟨obs,done⟩ := (trace_iff ok ready).mp first
    exact ⟨obs,t,done,last⟩
  · rintro ⟨obs,t,done,last⟩
    exact ⟨t,(trace_iff ok ready).mpr ⟨obs,done⟩,last⟩

theorem terminal (ok : Approved p s) (ready : Prepared r p s) (trace : Run e call r p s t) :
    Finished r s t :=
  ((trace_iff ok ready).mp trace).2.finished ready

theorem unique {other : Expansion S} (ok : Approved p s) (ready : Prepared r p s)
    (a : Run e call r p s t) (b : Run other call r p s u) : t = u :=
  ((trace_iff ok ready).mp a).2.deterministic ((trace_iff ok ready).mp b).2

end JsProof.Test262.IntrinsicVerifyComposition
