import JPreservationGlobalResult

/-!
The script trees have no labels before annotation. The transformation
installs the empty label on the while statement, which makes the
unlabelled continue target this loop. The block itself may be empty.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


def again : Stmt := F.stat_continue_1 ⟨emptyLab,.nullary⟩

def rawBlock (jump : Bool) : Stmt :=
  F.stat_block_1 (if jump then F.sym47 again F.nil_0 else F.nil_0)

def rawWhile (guard jump : Bool) : Stmt :=
  F.stat_while_3 F.nil_0 (Branch.literal guard) (rawBlock jump)

def loopFile (strict guard jump : Bool) := single strict (rawWhile guard jump)

theorem again_code : again.val = Loop.againStmt :=
  node_eq r908 (single_ok (Source.clean .emptyLabel))

theorem again_source : Source .t_stat Loop.againStmt :=
  .node rfl (.group28 .stat_continue_1) r908 (.args .emptyLabel .noArgs)

theorem block_source (jump : Bool) : Source .t_stat (Loop.bodyOf jump) := by
  cases jump
  · exact Sequence.block_source .nil
  · exact Sequence.block_source (.cons again_source .nil)

theorem block_eq (jump : Bool) : (rawBlock jump).val = Loop.bodyOf jump := by
  cases jump
  · exact Sequence.block_code (code := F.nil_0) Sequence.nil_list .nil
  · have items : (F.sym47 again F.nil_0).val = ls [Loop.againStmt] := by
      change op {} "::" [again.val,(@F.nil_0 .t_stat).val] = _
      rw [again_code]
      exact Sequence.singleton_list again_source.clean
    exact Sequence.block_code items (.cons again_source .nil)

theorem body_typed (jump : Bool) : Has .t_stat (Loop.bodyOf jump) :=
  block_eq jump ▸ (rawBlock jump).property

theorem before (guard jump : Bool) :
    Loop.Program nilV (Branch.literal guard).val (Loop.bodyOf jump) :=
  ⟨.nil,(Branch.boolean_atom nilV guard).source,block_source jump,
   nil_eq (α := .t_label) ▸ (@F.nil_0 .t_label).property,
   (Branch.literal guard).property,body_typed jump⟩

theorem after (guard jump : Bool) :
    Loop.Program Loop.plain (Branch.literal guard).val (Loop.bodyOf jump) :=
  ⟨Loop.plain_source,(Branch.boolean_atom nilV guard).source,block_source jump,
   Loop.plain_typed,(Branch.literal guard).property,body_typed jump⟩

theorem while_eq (guard jump : Bool) :
    (rawWhile guard jump).val = Loop.loop nilV (Branch.literal guard).val (Loop.bodyOf jump) := by
  change op {} "stat_while"
    [(@F.nil_0 .t_label).val,(Branch.literal guard).val,(rawBlock jump).val] = _
  rw [nil_eq,block_eq]
  exact node_eq r974 (three_ok Catch.nil_ok (before guard jump).expression.clean
    (block_source jump).clean)

theorem literal_shape (guard : Bool) :
    (Branch.literal guard).val = .node "expr_literal" [.node "literal_bool" [flag guard]] :=
  node_eq r256 (single_ok (Source.clean (.boolLiteral guard)))

theorem loop_annotation (strict guard jump : Bool) :
    annotate (flag strict) [] (Loop.loop nilV (Branch.literal guard).val (Loop.bodyOf jump))
      = Loop.literalLoop guard (Loop.bodyOf jump) := by
  unfold Loop.literalLoop
  rw [literal_shape]
  cases jump <;> simp [Loop.loop,Loop.plain,Loop.bodyOf,Loop.againStmt,Sequence.block,
    nilV,emptyLab,atom,ls,annotate,flag]

theorem no_variables (guard jump : Bool) :
    collectVars (Loop.literalLoop guard (Loop.bodyOf jump)) = [] := by
  unfold Loop.literalLoop
  rw [literal_shape]
  cases jump <;> simp [Loop.loop,Loop.plain,Loop.bodyOf,Loop.againStmt,Sequence.block,
    emptyLab,atom,ls,collectVars,flag]

theorem raw_source (guard jump : Bool) : Source .t_stat (rawWhile guard jump).val :=
  (while_eq guard jump).symm ▸ (before guard jump).source

theorem loop_code (strict guard jump : Bool) :
    (loopFile strict guard jump).val =
      one strict (Loop.loop nilV (Branch.literal guard).val (Loop.bodyOf jump)) := by
  have code := statement_entry (stmt := rawWhile guard jump) (raw_source guard jump) strict
  rw [while_eq] at code
  exact code

theorem loop_entry (strict guard jump : Bool) :
    Single (loopFile strict guard jump) strict (Loop.literalLoop guard (Loop.bodyOf jump)) :=
  .of_source (before guard jump).source (loop_code strict guard jump) (after guard jump).source
    (loop_annotation strict guard jump) (no_variables guard jump)

end JsProof.JSCert.Typed.Invariant.Script.Global
