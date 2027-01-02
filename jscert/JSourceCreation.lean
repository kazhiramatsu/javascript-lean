import JSourceCreationLock

/-! Strict function-object creation in the repaired JSCert execution
relation, JsPrettyRules.v 3082–3137. The concrete input constructor and
the raw node are interchangeable by extensionality of typed syntax.
Every invocation returns the actual new heap and the original address. -/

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

theorem length_code (n : Nat) (ok : StateOK st.val) :
    (F.spec_creating_function_object_1_3 F.true_0 (pointer n) (success st)).val =
      .node "spec_creating_function_object_1" [yes,ArgObject.addr n,normalOut st.val yes] := by
  change op {} _ [F.true_0.val,ArgObject.addr n,(success st).val] = _
  rw [true_bit,show (success st).val = _ from ArgObject.positive ok]
  exact node_eq r679 (three_ok yes_clean (pointer_clean _) (positive_ok ok))

theorem Build.after_length (b : Build st scope cmds source n)
    (tree : e.val = .node "spec_creating_function_object_1"
      [yes,ArgObject.addr n,normalOut b.measured.val yes]) :
    Execution.Derives cfg (.expr b.base cx e out) ↔ out = b.answer := by
  constructor
  · intro run
    cases Local.at_spec_creating_function_object_1 run tree
        (quiet_normal rfl b.prepare.state (.value (.primitive (.boolean true)))) with
    | red_spec_creating_function_object_1 _ t _ strict p bit before _ stage child =>
      obtain ⟨mode,pEq,ret⟩ := triple (unwrap r679 tree).2
      have addr : p = pointer n := Subtype.ext pEq
      have same : t = b.measured := ArgObject.recover (bit := bit) ret
      have strictEq : strict = F.true_0 := Subtype.ext (mode.trans true_bit.symm)
      rw [addr,same] at stage
      rw [strictEq,addr,same,(b.prototype_iff (proto_code n)).mp stage] at child
      exact (b.caller_iff (caller_code n b.attach.frame.state)).mp child
  · intro eq
    have code := Subtype.ext (tree.trans (length_code n b.prepare.state).symm)
    rw [code,eq]
    exact .red_spec_creating_function_object_1 _ _ _ _ _ F.true_0 (success b.attached) _
      ((b.prototype_iff (proto_code n)).mpr rfl)
      ((b.caller_iff (caller_code n b.attach.frame.state)).mpr rfl)

def create (scope : Local.Path) (cmds : List Param.Command) (source : E .t_string) :=
  F.spec_creating_function_object_4 ArgObject.formal (Binding.functionBody cmds source) scope F.true_0

def request (scope : Local.Path) (cmds : List Param.Command) (source : E .t_string) :=
  T.node "spec_creating_function_object"
    [Binding.names,(Binding.functionBody cmds source).val,scope.val,yes]

theorem Build.code (b : Build st scope cmds source n) :
    (create scope cmds source).val = request scope cmds source := by
  obtain ⟨_,spelling⟩ := b.placed.spelling
  have src : source.val.ok = true := spelling.symm ▸ text_clean _
  change op {} _ [ArgObject.formal.val,(Binding.functionBody cmds source).val,
    scope.val,F.true_0.val] = _
  rw [ArgObject.formal_eq,true_bit]
  exact node_eq r678 (Catch.four_ok Binding.names_ok (Binding.function_ok cmds src)
    (b.placed.chain.clean b.placed.state) yes_clean)

theorem Build.run (b : Build st scope cmds source n) :
    Execution.Derives cfg (.expr st cx (create scope cmds source) b.answer) := by
  exact .red_spec_creating_function_object st cx b.base Binding.base Binding.getter
    Binding.callable (Binding.closure scope cmds source) measure (pointer n) ArgObject.formal
    (Binding.functionBody cmds source) scope F.true_0 (success b.measured) b.answer
    rfl rfl rfl rfl (b.placed.allocated.mpr ⟨rfl,rfl⟩) rfl
    ((b.length.iff (arity_request n)).mpr rfl)
    ((b.after_length (length_code n b.prepare.state)).mpr rfl)

theorem Build.force (b : Build st scope cmds source n)
    (run : Execution.Derives cfg (.expr st cx e out)) (tree : e.val = request scope cmds source) :
    out = b.answer := by
  unfold request at tree
  cases Local.at_spec_creating_function_object run tree (quiet rfl) with
  | red_spec_creating_function_object _ _ u obj get call details attr p names bd outer
      strict before _ initial assign callable slots alloc descriptor write child =>
    obtain ⟨parameters,body,path,mode⟩ := Catch.quad (unwrap r678 tree).2
    have argsEq : names = ArgObject.formal := Subtype.ext (parameters.trans ArgObject.formal_eq.symm)
    have bodyEq : bd = Binding.functionBody cmds source := Subtype.ext body
    have scopeEq : outer = scope := Subtype.ext path
    have strictEq : strict = F.true_0 := Subtype.ext (mode.trans true_bit.symm)
    rw [slots,callable,assign,initial,scopeEq,argsEq,bodyEq] at alloc
    obtain ⟨addr,same⟩ := b.placed.allocated.mp alloc
    rw [addr,same,descriptor,argsEq] at write
    rw [addr,same,strictEq,(b.length.iff (arity_request n)).mp write] at child
    exact (b.after_length (length_code n b.prepare.state)).mp child

theorem Build.iff (b : Build st scope cmds source n) :
    Execution.Derives cfg (.expr st cx (create scope cmds source) out) ↔ out = b.answer := by
  refine ⟨fun run => b.force run b.code,?_⟩
  rintro rfl
  exact b.run

theorem Build.response (b : Build st scope cmds source n) (cfg : Input) (cx : Ctx) :
    Response cfg st cx (request scope cmds source) (normalOut b.result.val (ArgObject.addr n)) :=
  ⟨⟨_,_,b.code,b.answer_eq,b.run⟩,fun run tree =>
    (congrArg Subtype.val (b.force run tree)).trans b.answer_eq⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.length_code
#print axioms JsProof.JSCert.Source.Creation.Build.after_length
#print axioms JsProof.JSCert.Source.Creation.Build.code
#print axioms JsProof.JSCert.Source.Creation.Build.run
#print axioms JsProof.JSCert.Source.Creation.Build.force
#print axioms JsProof.JSCert.Source.Creation.Build.iff
#print axioms JsProof.JSCert.Source.Creation.Build.response
