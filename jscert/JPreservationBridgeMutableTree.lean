import JPreservationBridgeMutableSyntax

/-!
Both versions of the header are fully typed before running the body.
The proof uses the actual optional update expression. The initial
variable declaration has one pair in its declaration list.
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

def Counter.lookupKey (p : Counter) : Branch.Expr :=
  ⟨Local.identifier p.key,Local.identifier_typed p.named⟩

theorem Counter.store_source (p : Counter) (b : Bool) : Source .t_expr (ForLoop.store p.key b) :=
  Local.assign_source (Local.identifier_source p.named) (ForLoop.constant_source b)

theorem Counter.store_typed (p : Counter) (b : Bool) : Has .t_expr (ForLoop.store p.key b) := by
  have ty := (F.expr_assign_3 p.lookupKey F.None_0 (ForLoop.constant b)).property
  rw [Local.assign_eq (lhs := p.lookupKey) (rhs := ForLoop.constant b)
    (Local.identifier_source p.named).clean (ForLoop.constant_source b).clean] at ty
  exact ty

def Counter.setting (p : Counter) (b : Bool) : Branch.Expr :=
  ⟨ForLoop.store p.key b,p.store_typed b⟩

def Counter.updateTree (p : Counter) : E (.opt .t_expr) :=
  if p.enter then F.Some_1 (p.setting false) else F.None_0

theorem Counter.update_code (p : Counter) : p.updateTree.val = p.change := by
  unfold updateTree change
  split
  · exact ForLoop.some_value (e := p.setting false) (p.store_source false).clean
  · exact ForLoop.no_init

theorem Counter.update_source (p : Counter) : Source (.opt .t_expr) p.updateTree.val := by
  rw [p.update_code,change]
  split
  · exact .some (p.store_source false)
  · exact .none

def Counter.command (p : Counter) (labs : Switch.Labels) (body : Stmt) : Stmt :=
  let guard := F.Some_1 p.lookupKey
  if p.inside then
    F.stat_for_var_5 labs (ForLoop.decl p.label p.enter) guard p.updateTree body
  else
    F.stat_for_5 labs (F.Some_1 (p.setting p.enter)) guard p.updateTree body

theorem Counter.layout (p : Counter) {labs : Switch.Labels} {body : Stmt}
    (labels : Source (.seq .t_label) labs.val)
    (source : Source .t_stat body.val) (code : body.val = Sequence.block p.body.terms) :
    Source .t_stat (p.term labs.val) ∧ (p.command labs body).val = p.term labs.val := by
  have key := Source.some (Local.identifier_source p.named)
  have next := p.update_source
  rw [p.update_code] at next
  have guard := ForLoop.some_value (e := p.lookupKey) (Local.identifier_source p.named).clean
  have block := source
  rw [code] at block
  simp only [command,term]
  split
  · have decl : Source (.seq Local.itemType)
        (Local.initializedList p.key (ForLoop.boolean p.enter)) :=
      .cons (.pair (.text p.named) (.some (ForLoop.constant_source p.enter))) .nil
    refine ⟨.node rfl (.group29 .stat_for_var_5) r930
      (.args labels (.args decl (.args key (.args next (.args block .noArgs))))),?_⟩
    change op {} "stat_for_var" [labs.val,(ForLoop.decl p.label p.enter).val,
      (F.Some_1 p.lookupKey).val,p.updateTree.val,body.val] = _
    rw [ForLoop.decl_eq (key := p.label) p.named,guard,p.update_code,code]
    exact node_eq r930 (Catch.five_ok labels.clean decl.clean key.clean next.clean block.clean)
  · have expr := Source.some (p.store_source p.enter)
    refine ⟨.node rfl (.group29 .stat_for_5) r920
      (.args labels (.args expr (.args key (.args next (.args block .noArgs))))),?_⟩
    change op {} "stat_for" [labs.val,(F.Some_1 (p.setting p.enter)).val,
      (F.Some_1 p.lookupKey).val,p.updateTree.val,body.val] = _
    rw [ForLoop.some_value (e := p.setting p.enter) (p.store_source p.enter).clean,
      guard,p.update_code,code]
    exact node_eq r920 (Catch.five_ok labels.clean expr.clean key.clean next.clean block.clean)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
