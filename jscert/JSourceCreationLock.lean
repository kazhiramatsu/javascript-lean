import JSourceCreationPrototype

/-! JsPrettyRules.v 3122–3137. The strict branch must define both
restricted accessor descriptors before returning the function pointer.
No ordinary property may be substituted for either accessor. -/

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

def Build.answer (b : Build st scope cmds source n) : Out := F.out_ter_2 b.result (pointer n)

theorem Build.answer_eq (b : Build st scope cmds source n) :
    b.answer.val = normalOut b.result.val (ArgObject.addr n) :=
  Immutable.returned b.function.state b.function.live

theorem finish_code (n : Nat) (ok : StateOK st.val) :
    (F.spec_creating_function_object_4_2 (pointer n) (success st)).val =
      .node "spec_creating_function_object_4" [ArgObject.addr n,normalOut st.val yes] := by
  change op {} _ [ArgObject.addr n,(success st).val] = _
  rw [show (success st).val = _ from ArgObject.positive ok]
  exact node_eq r682 (both_ok (pointer_clean _) (positive_ok ok))

theorem Build.finish_iff (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_4"
      [ArgObject.addr n,normalOut b.result.val yes]) :
    Execution.Derives cfg (.expr b.blocked cx e out) ↔ out = b.answer := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_4 run tree
        (quiet_normal rfl b.function.state (.value (.primitive (.boolean true)))) with
    | red_spec_creating_function_object_4 _ t _ p bit =>
      obtain ⟨pEq,ret⟩ := pair_args (unwrap r682 tree).2
      have addr : p = pointer n := Subtype.ext pEq
      have same : t = b.result := ArgObject.recover (bit := bit) ret
      rw [addr,same]
      rfl
  · intro eq
    have code := Subtype.ext (tree.trans (finish_code n b.function.state).symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_4 _ _ _ _ F.true_0

theorem arguments_code (n : Nat) (ok : StateOK st.val) :
    (F.spec_creating_function_object_3_2 (pointer n) (success st)).val =
      .node "spec_creating_function_object_3" [ArgObject.addr n,normalOut st.val yes] := by
  change op {} _ [ArgObject.addr n,(success st).val] = _
  rw [show (success st).val = _ from ArgObject.positive ok]
  exact node_eq r681 (both_ok (pointer_clean _) (positive_ok ok))

theorem Build.arguments_iff (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_3"
      [ArgObject.addr n,normalOut b.blocked.val yes]) :
    Execution.Derives cfg (.expr b.attached cx e out) ↔ out = b.answer := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_3 run tree
        (quiet_normal rfl b.blockCaller.frame.state (.value (.primitive (.boolean true)))) with
    | red_spec_creating_function_object_3 _ t _ thrower desc p bit before _ value fields write child =>
      obtain ⟨pEq,ret⟩ := pair_args (unwrap r681 tree).2
      have addr : p = pointer n := Subtype.ext pEq
      have same : t = b.blocked := ArgObject.recover (bit := bit) ret
      rw [fields,value,addr,same] at write
      rw [addr,same,(b.blockArguments.iff (arguments_request n)).mp write] at child
      exact (b.finish_iff (finish_code n b.function.state)).mp child
  · intro eq
    have code := Subtype.ext (tree.trans (arguments_code n b.blockCaller.frame.state).symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_3 _ _ _ ArgObject.throwing ArgObject.denied
      _ F.true_0 (success b.result) _ rfl rfl ((b.blockArguments.iff (arguments_request n)).mpr rfl)
      ((b.finish_iff (finish_code n b.function.state)).mpr rfl)

theorem caller_code (n : Nat) (ok : StateOK st.val) :
    (F.spec_creating_function_object_2_3 F.true_0 (pointer n) (success st)).val =
      .node "spec_creating_function_object_2" [yes,ArgObject.addr n,normalOut st.val yes] := by
  change op {} _ [F.true_0.val,ArgObject.addr n,(success st).val] = _
  rw [true_bit,show (success st).val = _ from ArgObject.positive ok]
  exact node_eq r680 (three_ok yes_clean (pointer_clean _) (positive_ok ok))

theorem Build.caller_iff (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_2"
      [yes,ArgObject.addr n,normalOut b.attached.val yes]) :
    Execution.Derives cfg (.expr b.measured cx e out) ↔ out = b.answer := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_2 run tree
        (quiet_normal rfl b.attach.frame.state (.value (.primitive (.boolean true)))) with
    | red_spec_creating_function_object_2_not_strict =>
      have bad := false_bit.symm.trans (triple (unwrap r680 tree).2).1
      cases bad
    | red_spec_creating_function_object_2_strict _ t _ thrower desc p bit before _ value fields write child =>
      obtain ⟨_,pEq,ret⟩ := triple (unwrap r680 tree).2
      have addr : p = pointer n := Subtype.ext pEq
      have same : t = b.attached := ArgObject.recover (bit := bit) ret
      rw [fields,value,addr,same] at write
      rw [addr,same,(b.blockCaller.iff (caller_request n)).mp write] at child
      exact (b.arguments_iff (arguments_code n b.blockCaller.frame.state)).mp child
  · intro eq
    have code := Subtype.ext (tree.trans (caller_code n b.attach.frame.state).symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_2_strict _ _ _ ArgObject.throwing ArgObject.denied
      _ F.true_0 (success b.blocked) _ rfl rfl ((b.blockCaller.iff (caller_request n)).mpr rfl)
      ((b.arguments_iff (arguments_code n b.blockCaller.frame.state)).mpr rfl)

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.Build.answer_eq
#print axioms JsProof.JSCert.Source.Creation.finish_code
#print axioms JsProof.JSCert.Source.Creation.Build.finish_iff
#print axioms JsProof.JSCert.Source.Creation.arguments_code
#print axioms JsProof.JSCert.Source.Creation.Build.arguments_iff
#print axioms JsProof.JSCert.Source.Creation.caller_code
#print axioms JsProof.JSCert.Source.Creation.Build.caller_iff
