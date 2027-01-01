import JPreservationBridgeMutablePlan
import JPreservationBridgeMutableAnnotation
import JPreservationBridgeEval

/-!
Recover the complete typed program both before and after add_infos.
The preparation proof retains declarations rather than using the
variable-free Ready projection for the earlier fragments.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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

theorem Counter.entries (p : Counter) (bridge : Projects (Execution.Derives cfg))
    {labs : Switch.Labels} (labels : Source (.seq .t_label) labs.val) :
    Series.Entries (p.items labs.val) := by
  have h : Start cfg F.state_initial_0 (Global.entry false) :=
    ⟨bridge,initial_typed_state,Global.entry_context false⟩
  obtain ⟨src,eq⟩ := p.layout labels (p.block_source h) (p.block_code h)
  have typed := (p.command labs (p.block h)).property
  rw [eq] at typed
  have before : Series.Entries (if p.inside then [] else [p.bare]) := by
    split
    · exact .nil
    · have init := p.bare_effect (cfg := cfg) h.state h.context
      exact Series.Entries.nil.push init.source init.statement
  have leading := before.push (Series.eval_source p.prior.literal) (Series.eval_typed p.prior.literal)
  have all := leading.push src typed
  rw [List.append_assoc] at all
  exact all

theorem Counter.original (p : Counter) (bridge : Projects (Execution.Derives cfg)) :
    Series.Entries p.raw := by
  have empty : (@F.nil_0 .t_label).val = nilV := compute_eq (xs := []) r321 rfl rfl
  let labs : Switch.Labels := ⟨nilV,empty ▸ (@F.nil_0 .t_label).property⟩
  exact p.entries bridge (labs := labs) .nil

theorem Counter.annotated (p : Counter) {file : Prog}
    (source : Series.Entries p.raw) (bound : file.val = Series.top strict p.raw) :
    (Global.prepare file).val = Series.top strict p.code := by
  change op {} "add_infos_prog" [F.strictness_false_0.val,file.val] = _
  have initial : F.strictness_false_0.val = no := compute_eq (xs := []) r985 rfl rfl
  rw [initial,bound]
  rw [compute_eq (v := annotate no [] (Series.top strict p.raw)) r81
    (both_ok Catch.no_ok (source.syntax strict).clean) rfl,Series.annotation,(p.info strict).1]

theorem Counter.declared (p : Counter) {file : Prog}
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

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
