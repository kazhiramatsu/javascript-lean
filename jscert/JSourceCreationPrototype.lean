import JSourceCreationFrame
import JPreservationWithLiteral

/-! JsPrettyRules.v 3082–3096. Create the prototype with new Object(),
install its constructor backlink, then link it to the original function.
Invert both intermediate replies before the following write. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

def success (st : St) : Out := F.out_ter_2 st F.true_0

theorem positive_ok (ok : StateOK st.val) :
    (normalOut st.val yes).ok = true :=
  normal_ok ok (.primitive (.boolean true))

theorem Build.attach_code (b : Build st scope cmds source n) :
    (F.spec_creating_function_object_proto_2_3 (pointer n) (pointer (n+1))
      (success b.shell)).val =
      .node "spec_creating_function_object_proto_2"
        [ArgObject.addr n,ArgObject.addr (n+1),normalOut b.shell.val yes] := by
  change op {} _ [ArgObject.addr n,ArgObject.addr (n+1),(success b.shell).val] = _
  rw [show (success b.shell).val = _ from ArgObject.positive b.backref.frame.state]
  exact node_eq r685 (three_ok (pointer_clean _) (pointer_clean _) (positive_ok b.backref.frame.state))

theorem Build.attaches (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_proto_2"
      [ArgObject.addr n,ArgObject.addr (n+1),normalOut b.shell.val yes]) :
    Execution.Derives cfg (.expr b.prepare.store cx e out) ↔ out = success b.attached := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_proto_2 run tree
        (quiet_normal rfl b.backref.frame.state (.value (.primitive (.boolean true)))) with
    | red_spec_creating_function_object_proto_2 _ t _ l p bit _ write =>
      obtain ⟨left,right,ret⟩ := triple (unwrap r685 tree).2
      have addr : l = pointer n := Subtype.ext left
      have proto : p = pointer (n+1) := Subtype.ext right
      have same : t = b.shell := ArgObject.recover (bit := bit) ret
      rw [addr,proto,same] at write
      exact (b.attach.iff (forward_request n (n+1))).mp write
  · intro eq
    have code := Subtype.ext (tree.trans b.attach_code.symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_proto_2 _ _ _ _ _ F.true_0 _
      ((b.attach.iff (forward_request n (n+1))).mpr rfl)

theorem Build.back_code (b : Build st scope cmds source n) :
    (F.spec_creating_function_object_proto_1_2 (pointer n) b.prepare.out).val =
      .node "spec_creating_function_object_proto_1"
        [ArgObject.addr n,normalOut b.prepare.store.val (ArgObject.addr (n+1))] := by
  change op {} _ [ArgObject.addr n,b.prepare.out.val] = _
  rw [b.prepare.out_eq]
  exact node_eq r684 (both_ok (pointer_clean _) (normal_ok b.prepare.final b.prepare.value))

theorem Build.backlink (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_proto_1"
      [ArgObject.addr n,normalOut b.prepare.store.val (ArgObject.addr (n+1))]) :
    Execution.Derives cfg (.expr b.measured cx e out) ↔ out = success b.attached := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_proto_1 run tree
        (quiet_normal rfl b.prepare.final (.value b.prepare.value)) with
    | red_spec_creating_function_object_proto_1 _ t _ l p before _ write child =>
      obtain ⟨left,ret⟩ := pair_args (unwrap r684 tree).2
      obtain ⟨same,right⟩ := WithStmt.read_out ret
      have addr : l = pointer n := Subtype.ext left
      have proto : p = pointer (n+1) := Subtype.ext (WithStmt.read_as r1015 rfl right)
      have state : t = b.prepare.store := Subtype.ext same
      rw [addr,proto,state] at write child
      have reply := (b.backref.iff (back_request n (n+1))).mp write
      rw [reply] at child
      exact (b.attaches b.attach_code).mp child
  · intro eq
    have code := Subtype.ext (tree.trans b.back_code.symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_proto_1 _ _ _ _ _ (success b.shell) _
      ((b.backref.iff (back_request n (n+1))).mpr rfl)
      ((b.attaches b.attach_code).mpr rfl)

theorem proto_code (n : Nat) :
    (F.spec_creating_function_object_proto_1 (pointer n)).val =
      .node "spec_creating_function_object_proto" [ArgObject.addr n] :=
  node_eq (xs := [ArgObject.addr n]) r683 (single_ok (pointer_clean n))

theorem Build.prototype_iff (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_proto" [ArgObject.addr n]) :
    Execution.Derives cfg (.expr b.measured cx e out) ↔ out = success b.attached := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_proto run tree (quiet rfl) with
    | red_spec_creating_function_object_proto _ _ l before _ made child =>
      have addr : l = pointer n := Subtype.ext (singleton (unwrap r683 tree).2)
      have reply := b.prepare.constructed made WithStmt.constructor_eq
      rw [addr,reply] at child
      exact (b.backlink b.back_code).mp child
  · intro eq
    have code := Subtype.ext (tree.trans (proto_code n).symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_proto _ _ _ b.prepare.out _
      b.prepare.create ((b.backlink b.back_code).mpr rfl)

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.positive_ok
#print axioms JsProof.JSCert.Source.Creation.Build.attach_code
#print axioms JsProof.JSCert.Source.Creation.Build.attaches
#print axioms JsProof.JSCert.Source.Creation.Build.back_code
#print axioms JsProof.JSCert.Source.Creation.Build.backlink
#print axioms JsProof.JSCert.Source.Creation.proto_code
#print axioms JsProof.JSCert.Source.Creation.Build.prototype_iff
