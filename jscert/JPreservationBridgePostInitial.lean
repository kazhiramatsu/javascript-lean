import JPreservationBridgePostLegacy

/-!
From raw ES5 syntax to an annotated, declaration-free script.
All abrupt suffixes and untaken arms participate in the source proof.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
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
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}

def Prepared (strict : Bool) (p : T) :=
  annotate (flag strict) [] p = p ∧ collectVars p = []

theorem Jump.info (j : Jump) (strict : Bool) : Prepared strict j.term := by
  cases j <;> simp [Prepared,term,exit,Loop.againStmt,emptyLab,atom,annotate,collectVars]

theorem Jump.branch_info (j : Jump) (xs : Arm) (strict : Bool) : Prepared strict (j.branch xs) := by
  obtain ⟨same,no⟩ := terms_info xs strict
  obtain ⟨target,none⟩ := j.info strict
  simp [Prepared,branch,Sequence.block,ls,annotate,collectVars,same,no,target,none]

theorem Transfer.info (j : Transfer) (strict : Bool) : Prepared strict j.term := by
  cases j with
  | direct jump => exact jump.info strict
  | conditional test a jump =>
    obtain ⟨same,no⟩ := jump.branch_info a strict
    unfold flag at same
    cases test with
    | positive other =>
      obtain ⟨alt,empty⟩ := opt_info other strict
      unfold flag at alt
      simp [Prepared,term,Choice.term,Branch.branch,Global.literal_shape,
        annotate,collectVars,same,no,alt,empty,flag]
    | negative other =>
      obtain ⟨alt,empty⟩ := block_info other strict
      unfold flag at alt
      simp [Prepared,term,Choice.term,Branch.branch,present,Global.literal_shape,
        annotate,collectVars,same,no,alt,empty,flag]

theorem Body.info (b : Body) (strict : Bool) : Prepared strict b.term := by
  cases b with
  | normal a => exact block_info a strict
  | interrupt a j b =>
    obtain ⟨x,nx⟩ := terms_info a strict
    obtain ⟨y,ny⟩ := terms_info b strict
    obtain ⟨z,nz⟩ := j.info strict
    simp [Prepared,term,Sequence.block,ls,annotate,collectVars,x,nx,y,ny,z,nz]

theorem Body.apply_labels (b : Body) (strict : Bool) :
    annotate (flag strict) [] (b.loop nilV) = b.loop Loop.plain ∧
      collectVars (b.loop Loop.plain) = [] := by
  obtain ⟨same,none⟩ := b.info strict
  unfold flag at same
  simp [loop,PostLoop.loop,Global.literal_shape,Loop.plain,nilV,ls,emptyLab,atom,annotate,
    collectVars,same,none,flag]

theorem prior_alignment (xs : Arm) (strict : Bool) :
    Series.Alignment strict (terms xs) (terms xs) := by
  induction xs with
  | nil => exact Series.Alignment.nil strict
  | cons a xs ih =>
    have h := (Series.Alignment.nil strict).eval a.literal
    have tail : Series.SyntaxOK (terms xs) := by
      intro z mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨Series.eval_source x.literal,Series.eval_typed x.literal⟩
    exact h.append ih tail

theorem Trial.alignment (p : Trial) (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    Series.Alignment strict (terms p.prior ++ [p.body.loop nilV])
      (terms p.prior ++ [p.body.loop Loop.plain]) := by
  have eff := p.body.effect (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict)
  have raw := raw_loop false eff.source eff.statement
  exact (prior_alignment _ strict).push (PostLoop.source raw) (PostLoop.typed raw)
    (p.body.apply_labels strict).1 (p.body.apply_labels strict).2

theorem Trial.legacy_iff (p : Trial) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {strict : Bool} {o : Out} (same : file.val = p.program strict) :
    Execution.Derives cfg (.javascript file o) ↔
      o.val = normalOut F.state_initial_0.val (slot p.old) := by
  have aligned := p.alignment bridge strict
  have eq : file = aligned.script := Subtype.ext
    (same.trans (aligned.entries.spelling strict).symm)
  rw [eq]
  have plan := p.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict)
  exact plan.script_iff aligned.ready

structure Legacy (cfg : Input) (p : Trial) (strict : Bool) (file : Prog) (o : Out) : Prop where
  same : file.val = p.program strict
  executed : Execution.Derives cfg (.javascript file o)
  certified : Certified (.javascript file o) F.state_initial_0.val (Global.entry strict).val
      F.state_initial_0.val (result "normal" (slot p.old))
  unique : ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o

theorem Trial.legacy_run (p : Trial) (bridge : Projects (Execution.Derives cfg))
    (strict : Bool) : ∃ file o, Legacy cfg p strict file o := by
  have aligned := p.alignment bridge strict
  have plan := p.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict)
  obtain ⟨o,run,cert,uniq⟩ := plan.script_unique aligned.ready
  exact ⟨aligned.script,o,aligned.entries.spelling strict,run,cert,uniq⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
