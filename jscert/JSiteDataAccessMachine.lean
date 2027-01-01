import JSiteDataAccessAll
import JSiteMachine

/-!
Checking that no internal operation is undefined and checking that the
supplied heap contains only ES5 values are distinct requirements. Even
the checked list machine can return the supplied external BigInt.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text} {cfg : Input} {s : State} {v : Objects.Value} {out : E .t_out}
  (good : Text.Representable name)

def scheduled (cfg : Input) (s : State) (name : Text) (valid : Text.Valid name) (out : E .t_out) :=
  Inspection.Steps cfg (fun _ => False) [.stat s cx (statement valid) out] []

theorem Hosted.machine_iff (bridge : Projects (Execution.Derives cfg)) (table : NoSymbols.Tables cfg)
    (h : Hosted cfg s good.1 v) :
    scheduled cfg s name good.1 out ↔ out.val = normalOut s.val (.val v) := by
  have input : InputOK (.stat s cx (statement good.1) out) :=
    entered h.state h.context (.stat (direct_source good))
  exact Inspection.closed_machine_iff.trans
    ((NoSymbols.execution_iff table (NoSymbols.ofInput input)).symm.trans (h.statement_iff good bridge))

theorem Hosted.machine_status (bridge : Projects (Execution.Derives cfg)) (table : NoSymbols.Tables cfg)
    (h : Hosted cfg s good.1 v) (run : scheduled cfg s name good.1 out) :
    ReadResult cfg s (member good.1) out v ∧ ReadResult cfg s (computed good.1) out v :=
  h.reads good bridge table ((h.statement_iff good bridge).mpr ((h.machine_iff good bridge table).mp run))

structure Rejected (cfg : Input) (s : State) (good : Text.Representable name) (v : Objects.Value) : Prop where
  host : Hosted cfg s good.1 v
  before : checkTables s.val = false
  executes : ∃ out, scheduled cfg s name good.1 out
  failed : ∀ out, scheduled cfg s name good.1 out →
    ReadResult cfg s (member good.1) out v ∧ ReadResult cfg s (computed good.1) out v ∧
    ¬ OutputOK (.stat s cx (statement good.1) out)

theorem Hosted.rejected (bridge : Projects (Execution.Derives cfg)) (table : NoSymbols.Tables cfg)
    (h : Hosted cfg s good.1 v) (reject : checkTables s.val = false) :
    Rejected cfg s good v := by
  refine ⟨h,reject,⟨_,(h.machine_iff good bridge table).mpr
    (DataGet.normal h.state.clean v true true true)⟩,?_⟩
  intro result run
  obtain ⟨left,right⟩ := h.machine_status good bridge table run
  exact ⟨left,right,fun safe => Bool.false_ne_true (reject.symm.trans (left.status.mpr safe))⟩

theorem bigint_runs (bridge : Projects (Execution.Derives {})) (z : Int) :
    (Datum.big z).WellFormed ∧ ∃ s, Rejected {} s x_valid (.primitive (.big z)) := by
  obtain ⟨valid,s,hosted,reject,_⟩ := external_big z
  exact ⟨valid,s,hosted.rejected x_valid bridge NoSymbols.defaultTables reject⟩

theorem bad_unit_runs (bridge : Projects (Execution.Derives {})) :
    ¬ (Datum.text [65536]).WellFormed ∧ ∃ s, Rejected {} s x_valid (.primitive (.text [65536])) := by
  obtain ⟨invalid,s,hosted,reject,_⟩ := external_bad_text
  exact ⟨invalid,s,hosted.rejected x_valid bridge NoSymbols.defaultTables reject⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
