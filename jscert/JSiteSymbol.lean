import JSiteTrace
import JSiteFaultBlock
import JExecutionIntro
import JSiteNode

/-!
A root-only test is strictly weaker than recursively testing defined,
even for the revised relation. The intermediate request used here carries
an exotic value of the host object library. It is outside the ES5 input
invariant and is not asserted to be reachable from a parsed program.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete Total Invariant ReferenceCases FaultCollision

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

def exotic : E .t_value :=
  let data : E .t_attributes_data := ⟨.attr (.data (.symbol 0) false false false),
      .data (.symbol 0) false false false⟩
  F.attributes_data_value_1 data

def later : Expr := F.expr_literal_1 (boolLiteral true)
def request (s : State) := F.expr_lazy_op_1_3 F.true_0 (F.ret_2 s exotic) later
def predicate := F.convert_value_to_boolean_1 exotic
def failure (s : State) : Typed.Outcome := F.out_ter_2 s predicate
def next (s : State) := F.expr_lazy_op_2_4 F.true_0 exotic (failure s) later
def conversion (s : State) (c : Typed.Context) :=
  Judgment.expr s c (F.spec_to_boolean_1 exotic) (failure s)

variable {s : State} {c : Typed.Context} {cfg : Input}

theorem rawExotic : exotic.val = .val (.symbol 0) :=
  compute_eq (k:="attributes_data_value") (xs:=[.attr (.data (.symbol 0) false false false)])
    r103 (by simp [T.ok]) rfl

theorem outside (s : T) : ¬ Invariant.Value s exotic.val := by
  rw [rawExotic]
  intro v
  cases v with
  | primitive p => cases p

theorem failed : predicate.val = .fault "convert_value_to_boolean" := by
  have rt := r154
  unfold route at rt
  change op {} "convert_value_to_boolean" [exotic.val] = _
  rw [rawExotic]
  simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,List.length_nil,rt]
  <;> rfl

theorem ko : predicate.val.ok = false := by simp [failed,T.ok]

theorem undefinedAt (s : State) : (failure s).val = .fault "out_ter" := by
  let p := F.prim_bool_1 predicate
  let v := F.value_prim_1 p
  let r := F.resvalue_value_1 v
  let o := F.res_normal_1 r
  have bp : p.val.ok = false := by
    change (op {} "prim_bool" [predicate.val]).ok = _
    simp [op,ko,T.ok]
  have bv : v.val.ok = false := by
    change (op {} "value_prim" [p.val]).ok = _
    simp [op,bp,T.ok]
  have br : r.val.ok = false := by
    change (op {} "resvalue_value" [v.val]).ok = _
    simp [op,bv,T.ok]
  have bo : o.val.ok = false := by
    change (op {} "res_normal" [r.val]).ok = _
    simp [op,br,T.ok]
  change op {} "out_ter" [s.val,o.val] = _
  simp [op,bo]

theorem visibleFailure (s : State) (c : Typed.Context) : defined (conversion s c) = false := by
  simp [defined,conversion,undefinedAt,T.ok]

theorem changed (s : State) (v : E .t_value) :
    next s = F.expr_lazy_op_2_4 predicate v (failure s) later := by
  apply Subtype.ext
  change op {} "expr_lazy_op_2" [F.true_0.val,exotic.val,(failure s).val,later.val] =
    op {} "expr_lazy_op_2" [predicate.val,v.val,(failure s).val,later.val]
  simp [op,ko,undefinedAt,T.ok]

theorem literal : later.val = .node "expr_literal" [(boolLiteral true).val] :=
  node_eq (k:="expr_literal") (xs:=[(boolLiteral true).val]) r256 (by simp [boolLiteral,flag,T.ok])

theorem actual (s : State) (h : s.val.ok = true) :
    (request s).val = .node "expr_lazy_op_1" [yes,
      .node "specret_val" [s.val,.val (.symbol 0)],later.val] := by
  have rr : (F.ret_2 s exotic).val = .node "specret_val" [s.val,exotic.val] :=
    compute_eq (k:="ret") (xs:=[s.val,exotic.val]) r486 (by simp [h,rawExotic,T.ok]) rfl
  have e : later.val.ok = true := by simp [literal,boolLiteral,flag,T.ok]
  change op {} "expr_lazy_op_1" [yes,(F.ret_2 s exotic).val,later.val] = _
  rw [rr,rawExotic]
  exact node_eq r253 (by simp [e,h,yes,flag,T.ok])

theorem continuation (cfg : Input) (s : State) (c : Typed.Context) (v : E .t_value) :
    Derives cfg (.expr s c (next s) (finish s v)) ∧
    Execution.Derives cfg (.expr s c (next s) (finish s v)) := by
  rw [changed s v]
  exact ⟨.red_expr_lazy_op_2_first s s c predicate predicate later v rfl,
    .red_expr_lazy_op_2_first s s c predicate predicate later v rfl⟩

theorem available (cfg : Input) (s : State) (c : Typed.Context) (v : E .t_value) :
    Derives cfg (.expr s c (request s) (finish s v)) ∧
    Execution.Derives cfg (.expr s c (request s) (finish s v)) := by
  obtain ⟨t,u⟩ := continuation cfg s c v
  exact ⟨.red_expr_lazy_op_1 s s c F.true_0 later exotic (failure s) _
      (.red_spec_to_boolean s c exotic predicate rfl) t,
    .red_expr_lazy_op_1 s s c F.true_0 later exotic (failure s) _
      (.red_spec_to_boolean s c exotic predicate rfl) u⟩

end JsProof.JSCert.Typed.Inspection
