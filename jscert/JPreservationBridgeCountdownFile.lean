import JPreservationBridgeCountdownTree

/-!
Label preparation and declaration collection are evaluated on the full
program. The guard is an assignment expression, not a new declaration.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

theorem Program.term_info (p : Program) (mode : Bool) :
    annotate (flag mode) [] (p.term nilV) = p.term Loop.plain ∧
      collectVars (p.term Loop.plain) = [] := by
  obtain ⟨same,no⟩ := p.body.info mode
  simp [ls,annotate,collectVars,flag] at same no
  simp [term,Loop.loop,Numeric.subtractOne,Numeric.change,Numeric.compound,
    Numeric.Opcode.raw,Numeric.Opcode.name,Local.identifier,Numeric.literal,
    Series.expr,Program.key,Sequence.block,Loop.plain,nilV,ls,emptyLab,atom,
    units,present,num,annotate,collectVars,same,flag]
  exact no

theorem Program.info (p : Program) (mode : Bool) :
    Series.adjust mode p.raw = p.code ∧ collectVars (Series.top mode p.code) = [p.key] := by
  obtain ⟨code,vars⟩ := p.term_info mode
  obtain ⟨prior,empty⟩ := Series.literal_info mode p.prior.literal
  have plain : collectVars (flag mode) = [] := by simp [collectVars,flag]
  simp [Series.adjust,raw,Program.code,items,Series.evaluate,Series.expr,Series.top,
    program,Series.items,element,ls,Numeric.declare,Local.initializedList,Local.initialized,
    pair,present,Numeric.literal,num,plain,Program.key,units,annotate,collectVars,T.atN,
    T.args,prior,empty,code,vars]

theorem Program.original (p : Program) (bridge : Projects (Execution.Derives cfg)) :
    Series.Entries p.raw := by
  have empty : (@F.nil_0 .t_label).val = nilV := compute_eq (xs := []) r321 rfl rfl
  let labs : Switch.Labels := ⟨nilV,empty ▸ (@F.nil_0 .t_label).property⟩
  exact p.entries bridge (labs := labs) .nil

theorem Program.annotated (p : Program) {file : Prog}
    (source : Series.Entries p.raw) (bound : file.val = Series.top strict p.raw) :
    (Global.prepare file).val = Series.top strict p.code := by
  change op {} "add_infos_prog" [F.strictness_false_0.val,file.val] = _
  have initial : F.strictness_false_0.val = no := compute_eq (xs := []) r985 rfl rfl
  rw [initial,bound]
  rw [compute_eq (v := annotate no [] (Series.top strict p.raw)) r81
    (both_ok Catch.no_ok (source.syntax strict).clean) rfl,Series.annotation,(p.info strict).1]

theorem Program.declared (p : Program) {file : Prog}
    (bridge : Projects (Execution.Derives cfg))
    (bound : file.val = Series.top strict p.raw) :
    Local.EvalDeclarations (Global.prepare file).val [p.key] strict := by
  rw [p.annotated (p.original bridge) bound]
  have ok : Series.Entries p.code := p.entries bridge (labs := plain) Loop.plain_source
  have clean := (ok.syntax strict).clean
  refine ⟨clean,Series.mode_raw ok strict,?_,?_⟩
  · apply compute_eq r444 (single_ok clean)
    change some (ls (((Series.top strict p.code).atN 1).args.filterMap
      (fun e => if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none))) = _
    rw [Series.functions_empty]
    rfl
  · rw [compute_eq (v := ls (collectVars (Series.top strict p.code))) r447
      (single_ok clean) rfl,(p.info strict).2]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
