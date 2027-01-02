import JSourceBindingProgram

/-! Heap well-formedness of the generated function slots.
Each command is closed with respect to object references. -/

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

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}
  {s t x m : T} {n i j : Nat} {word : Values.Text}

theorem linked_command (s : T) (command : Param.Command) : Linked s (Param.tree command) := by
  cases command with
  | write b =>
    simp [Param.tree,asStatement,Local.identifier,GuardInput.key,units,ForLoop.store,
      assign,ForLoop.boolean,Script.Series.expr,flag,absent,atom,Linked,LinkedAll,LiveValue]
  | reset b =>
    cases b <;> simp [Param.tree,reset_eq,Local.identifier,GuardInput.key,units,ForLoop.store,
      assign,ForLoop.boolean,Script.Series.expr,flag,absent,atom,present,
      Loop.bodyOf,Loop.againStmt,Sequence.block,ls,Loop.plain,emptyLab,Linked,LinkedAll,LiveValue]

theorem linked_body (s : T) (cmds : List Param.Command) :
    LinkedAll s (Param.body cmds) := by
  induction cmds with
  | nil => simp [Param.body,Param.code,present,Local.identifier,GuardInput.key,units,
      LinkedAll,Linked,LiveValue]
  | cons cmd more ih => exact ⟨linked_command s cmd,ih⟩

theorem linked_code (s : T) (cmds : List Param.Command) :
    Linked s (code cmds).val := by
  simp [code_eq,raw,Concrete.program,yes,flag,ls,Sequence.block,Linked,LinkedAll,
    LiveValue,linked_body]

theorem linked_function (s : T) (cmds : List Param.Command) (spelling : source.val = units word) :
    Linked s (functionBody cmds source).val := by
  have ok : source.val.ok = true := spelling.symm ▸ text_clean _
  rw [functionBody,(declarations cmds).body ok]
  simp [evalBody,spelling,units,Linked,LinkedAll,linked_code,LiveValue]

theorem linked_scope (state : StateOK s) (chain : Chain s capture) : Linked s capture := by
  rw [chain.list,ls,Linked]
  apply LinkedAll.of_mem
  intro a mem
  obtain ⟨idx,eq⟩ := state.env_index (chain.live _ mem)
  rw [eq]
  exact show Linked s (T.z idx) from trivial

structure Internal (s x : T) : Prop where
  content : ∃ m, x = record shape (text "Function") m ∧ m = ls m.args ∧
    UniqueKeys m ∧ Mapped m ∧ ∀ entry ∈ m.args, Linked s entry

theorem Internal.empty (s : T) : Internal s base.val :=
  ⟨nilV,base_eq,rfl,List.nodup_nil,(by intro _ h; cases h),(by intro _ h; cases h)⟩

theorem Internal.install (h : Internal s x) (k : String) (value : Linked s t) :
    Internal s (setSlot x k t) := by
  obtain ⟨m,rfl,_,unique,mapped,old⟩ := h.content
  obtain ⟨m',eq,uniq,entries,_⟩ := slot_update unique shape (text "Function") k t
  refine ⟨m',eq,?_,uniq,?_,?_⟩
  · unfold setSlot at eq
    dsimp only at eq
    split at eq <;> have field := congrArg (fun o => o.atN 2) eq
    · change removeKey m (atom k) = m' at field
      rw [← field]
      rfl
    · change _ = m' at field
      rw [← field]
      rfl
  · intro p mem
    rcases entries p mem with rfl | prior
    · exact Nat.lt_succ_self _
    · exact mapped _ prior
  · intro p mem
    rcases entries p mem with rfl | prior
    · simp [pair,atom,Linked,LinkedAll,value]
    · exact old _ prior

theorem Internal.batch (h : Internal s x) (fields : List (String × T))
    (closed : ∀ pair ∈ fields, Linked s pair.2) :
    Internal s (setSlots x fields) := by
  induction fields generalizing x with
  | nil => exact h
  | cons p rest ih =>
    exact ih (h.install p.1 (closed p (.head _))) (fun q mem => closed q (.tail _ mem))

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.linked_command
#print axioms JsProof.JSCert.Source.Binding.linked_body
#print axioms JsProof.JSCert.Source.Binding.linked_code
#print axioms JsProof.JSCert.Source.Binding.linked_function
#print axioms JsProof.JSCert.Source.Binding.linked_scope
#print axioms JsProof.JSCert.Source.Binding.Internal.empty
#print axioms JsProof.JSCert.Source.Binding.Internal.install
#print axioms JsProof.JSCert.Source.Binding.Internal.batch
