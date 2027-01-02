import JSourceBindingCreate

/-! Compile the accepted commands to the actual typed JSCert program.
The single block is also the one used by the mutable command semantics. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

def statement : Param.Command → E .t_stat
  | .write b => F.stat_expr_1 (Param.set b)
  | .reset jump => Param.loop jump false

def body : List Param.Command → E (.seq .t_stat)
  | [] => F.sym47 Param.ret F.nil_0
  | c :: cs => F.sym47 (statement c) (body cs)

def block (cmds : List Param.Command) := F.stat_block_1 (body cmds)

def code (cmds : List Param.Command) :=
  F.prog_intro_2 (Branch.bit true) (F.sym47 (F.element_stat_1 (block cmds)) F.nil_0)

def raw (cmds : List Param.Command) :=
  Concrete.program yes [.node "element_stat" [Sequence.block (Param.body cmds)]]

theorem statement_eq (c : Param.Command) : (statement c).val = Param.tree c := by
  cases c with
  | write b => exact node_eq r918 (single_ok (Param.store_source b).clean)
  | reset => rfl

theorem statement_ok (c : Param.Command) : (Param.tree c).ok = true := by
  cases c with
  | write b =>
    simp only [Param.tree,Local.asStatement,T.ok]
    exact single_ok (Param.store_source b).clean
  | reset jump => exact (Param.source jump false).clean

theorem ret_ok : Param.ret.val.ok = true := by
  rw [Param.code,T.ok]
  exact single_ok (present_ok (Local.identifier_source GuardInput.name).clean)

theorem body_ok (cmds : List Param.Command) : (ls (Param.body cmds)).ok = true := by
  simp only [ls,T.ok,Param.body,List.all_append,List.all_cons,List.all_nil,ret_ok,
    Bool.and_true,List.all_map,List.all_eq_true]
  exact fun c _ => statement_ok c

theorem body_eq (cmds : List Param.Command) : (body cmds).val = ls (Param.body cmds) := by
  induction cmds with
  | nil =>
    change op {} "::" [Param.ret.val,(@F.nil_0 .t_stat).val] = _
    rw [nil_eq]
    exact compute_eq r47 (both_ok ret_ok Catch.nil_ok) rfl
  | cons c cs ih =>
    change op {} "::" [(statement c).val,(body cs).val] = _
    rw [statement_eq,ih]
    exact compute_eq r47 (both_ok (statement_ok c) (body_ok cs)) rfl

theorem block_eq (cmds : List Param.Command) :
    (block cmds).val = Sequence.block (Param.body cmds) := by
  change op {} _ [(body cmds).val] = _
  rw [body_eq]
  exact node_eq r904 (single_ok (body_ok cmds))

theorem block_ok (cmds : List Param.Command) :
    (Sequence.block (Param.body cmds)).ok = true := by
  rw [Sequence.block,T.ok]
  exact single_ok (body_ok cmds)

theorem element_ok (cmds : List Param.Command) :
    (T.node "element_stat" [Sequence.block (Param.body cmds)]).ok = true := by
  rw [T.ok]
  exact single_ok (block_ok cmds)

theorem code_eq (cmds : List Param.Command) : (code cmds).val = raw cmds := by
  let element := T.node "element_stat" [Sequence.block (Param.body cmds)]
  have top : op {} "element_stat" [Sequence.block (Param.body cmds)] = element :=
    node_eq r177 (single_ok (block_ok cmds))
  have draft : op {} "::" [element,nilV] = ls [element] :=
    compute_eq r47 (both_ok (element_ok cmds) Catch.nil_ok) rfl
  have ok : (ls [element]).ok = true := by
    rw [ls,T.ok]
    exact single_ok (element_ok cmds)
  change op {} "prog_intro" [yes,op {} "::" [op {} "element_stat" [(block cmds).val],
    (@F.nil_0 .t_element).val]] = _
  rw [block_eq,top,nil_eq,draft]
  exact node_eq r445 (both_ok yes_clean ok)

theorem code_ok (cmds : List Param.Command) : (code cmds).val.ok = true := by
  rw [code_eq,raw,Concrete.program,T.ok]
  refine both_ok yes_clean ?_
  rw [ls,T.ok]
  exact single_ok (element_ok cmds)

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.statement_eq
#print axioms JsProof.JSCert.Source.Binding.statement_ok
#print axioms JsProof.JSCert.Source.Binding.ret_ok
#print axioms JsProof.JSCert.Source.Binding.body_ok
#print axioms JsProof.JSCert.Source.Binding.body_eq
#print axioms JsProof.JSCert.Source.Binding.block_eq
#print axioms JsProof.JSCert.Source.Binding.block_ok
#print axioms JsProof.JSCert.Source.Binding.element_ok
#print axioms JsProof.JSCert.Source.Binding.code_eq
#print axioms JsProof.JSCert.Source.Binding.code_ok
