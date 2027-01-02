import JSourceForInitExample
import JTIntro

/-! The original typed continuation has two outcomes even for a literal false test. Neither derivation needs an assumption about a parser or a numeric corner case. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

theorem ForInit.ref_test (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.spec st cx (F.spec_expr_get_value_conv_2 F.spec_to_boolean_0
      (Branch.literal false)) (F.vret_2 st F.false_0)) := by
  let v := Typed.literalValue (boolLiteral false)
  let result := F.out_ter_2 st v
  let read := F.ret_2 st v
  have val := Typed.Derives.red_expr_literal (cfg := cfg) st cx (boolLiteral false) v rfl
  have access := Typed.Derives.red_spec_ref_get_value_value (cfg := cfg) st cx v
  have next := Typed.Derives.red_spec_expr_get_value_1 st st cx v read access
  have get := Typed.Derives.red_spec_expr_get_value st cx (Branch.literal false) result read val next
  have image : v.val = flag false := (Window.Literal.boolean false).convert
  have live : Typed.Invariant.Value st.val v.val := by
    rw [image]
    exact .primitive (.boolean false)
  have tail := (Branch.continue_pair (s := st) (t := st) (w := v) (c := cx) live).reference cfg
  have converted : Branch.truth v.val = false := by rw [image]; rfl
  rw [converted] at tail
  rw [ForLoop.false_receipt]
  exact .red_spec_expr_get_value_conv _ _ _ _ _ _ get tail

theorem ForInit.ref_fallthrough (cfg : Input) (st post : E .t_state)
    (cx : E .t_execution_ctx) (r : E .t_res) :
    Typed.Derives cfg (.stat st cx
      (F.stat_for_var_1_5 (F.out_ter_2 post r) F.nil_0 ForInit.test F.None_0 ForInit.empty)
      (F.out_ter_2 post F.resvalue_empty_0)) :=
  .red_stat_for_var_1 _ _ _ _ _ _ _ _ _
    (.red_stat_for_2_some _ _ _ _ _ _ _ _ _ (ForInit.ref_test cfg post cx)
      (.red_stat_for_3_false _ _ _ _ _ _ _ _))

theorem ForInit.ref_both (cfg : Input) (st : E .t_state)
    (cx : E .t_execution_ctx) {r : E .t_res}
    (h : Receiver.Jump (F.out_ter_2 post r)) :
    let exceptional := F.out_ter_2 post r
    let code := F.stat_for_var_1_5 exceptional F.nil_0 ForInit.test F.None_0 ForInit.empty
    Typed.Derives cfg (.stat st cx code exceptional) ∧
    Typed.Derives cfg (.stat st cx code (F.out_ter_2 post F.resvalue_empty_0)) ∧
    F.out_ter_2 post F.resvalue_empty_0 ≠ exceptional ∧
    Exact cfg st cx code exceptional := by
  intro exceptional code
  have shape : code.val = .node "stat_for_var_1" [exceptional.val,(@F.nil_0 .t_label).val,
      ForInit.test.val,(@F.None_0 .t_expr).val,ForInit.empty.val] :=
    node_eq r931 (Catch.five_ok h.clean ForInit.no_labels ForInit.test_ok
      ForLoop.no_init_clean ForInit.empty_ok)
  have clean : code.val.ok = true := by
    rw [shape,T.ok]
    exact Catch.five_ok h.clean ForInit.no_labels ForInit.test_ok
      ForLoop.no_init_clean ForInit.empty_ok
  refine ⟨.red_stat_abort _ _ _ _ ?_ h.abort ?_,ForInit.ref_fallthrough cfg st post cx r,
    ?_,Discard.init_tail h ForInit.no_labels ForInit.test_ok ForLoop.no_init_clean ForInit.empty_ok⟩
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [code.val] = op {} "Some" [exceptional.val]
    rw [node_eq r70 (single_ok h.clean)]
    exact compute_eq r378 (single_ok clean) (by rw [shape]; rfl)
  · change ¬ op {} "abort_intercepted_stat" [code.val] = yes
    rw [compute_eq (v := no) r78 (single_ok clean) (by rw [shape]; rfl)]
    exact fun bad => nomatch bad
  · intro eq
    exact Setter.no_return (s:=post.val) (r:=F.resvalue_empty_0.val) h (congrArg Subtype.val eq)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ForInit.ref_test
#print axioms JsProof.JSCert.Source.ForInit.ref_fallthrough
#print axioms JsProof.JSCert.Source.ForInit.ref_both
