import JPreservationBridgeSoloEffect

/-! Connect raw syntax to annotated labels and the top-level script. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open Sequence (Saved)
open Series (Plan)

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat}


theorem Solo.info (q : Solo) (strict : Bool) :
    annotate (flag strict) [] q.raw = q.code ∧ collectVars q.code = [] := by
  unfold raw code
  cases q with
  | single p => exact p.info strict
  | emptyIf x =>
    obtain ⟨same,none⟩ := Series.literal_info strict x.literal
    simp [ast,Branch.branch,Series.expr,block,terms,Sequence.block,ls,absent,atom,annotate,
      collectVars,same,none]
  | labeled x =>
    obtain ⟨same,none⟩ := Series.literal_info strict x.literal
    simp [ast,Labeled.wrap,labelKey,units,Series.evaluate,Series.expr,annotate,
      collectVars,same,none]
  | leave a b =>
    obtain ⟨same,none⟩ := terms_info a strict
    obtain ⟨other,noMore⟩ := terms_info b strict
    simp [ast,Labeled.wrap,labelKey,units,Labeled.named,stopLabel,Sequence.block,ls,annotate,
      collectVars,same,none,other,noMore]

theorem Solo.input_code (q : Solo) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    Source .t_stat q.raw ∧ Has .t_stat q.raw := by
  have eff := q.effect (st := st) (cx := cx) bridge hs hc alloc
  cases q with
  | single p => exact p.input_code (st := st) (cx := cx) bridge hs hc alloc
  | _ => exact ⟨eff.source,eff.statement⟩

theorem Solo.alignment (q : Solo) (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    Series.Alignment strict [q.raw] [q.code] := by
  obtain ⟨src,typed⟩ := q.input_code (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict) Series.at_start
  exact (Series.Alignment.nil strict).push src typed (q.info strict).1 (q.info strict).2

def Solo.initialPost (q : Solo) := q.store F.state_initial_0.val 1

theorem Solo.script_plan (q : Solo) (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    Plan cfg F.state_initial_0 (Global.entry strict) [q.code] q.initialPost
      (result "normal" (slot q.old)) :=
  .first (q.effect (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict) Series.at_start)

theorem Solo.legacy_iff (q : Solo) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {strict : Bool} {o : Out} (same : file.val = q.program strict) :
    Execution.Derives cfg (.javascript file o) ↔
      o.val = normalOut q.initialPost (slot q.old) := by
  have aligned := q.alignment bridge strict
  have eq : file = aligned.script := Subtype.ext
    (same.trans (aligned.entries.spelling strict).symm)
  rw [eq]
  exact (q.script_plan bridge strict).script_iff aligned.ready

structure LegacySolo (cfg : Input) (q : Solo) (strict : Bool) (file : Prog) (o : Out) : Prop where
  same : file.val = q.program strict
  executed : Execution.Derives cfg (.javascript file o)
  certified : Certified (.javascript file o) F.state_initial_0.val (Global.entry strict).val
      q.initialPost (result "normal" (slot q.old))
  unique : ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o

theorem Solo.legacy_run (q : Solo) (bridge : Projects (Execution.Derives cfg))
    (strict : Bool) : ∃ file o, LegacySolo cfg q strict file o := by
  have aligned := q.alignment bridge strict
  obtain ⟨o,run,cert,uniq⟩ := (q.script_plan bridge strict).script_unique aligned.ready
  exact ⟨aligned.script,o,aligned.entries.spelling strict,run,cert,uniq⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
