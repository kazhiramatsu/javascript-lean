import JPreservationBridgeTriedAnnotation

/-!
The loop header is the only declaration visible to eval. Apply the
ordinary program preparation and declaration-instantiation interfaces.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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


open Posted (Jump)
open Total.Heap
variable {n : Nat}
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

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
