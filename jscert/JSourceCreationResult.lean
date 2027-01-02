import JSourceCreation

/-! Read the result of function creation back as a typed location and
post-state. Either a different location or a pre-prototype heap rules
out a derivation, even if the internal call slots already agree. -/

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

theorem Build.selected (b : Build st scope cmds source n) :
    Execution.Derives cfg (.expr st cx (create scope cmds source) (F.out_ter_2 post fn)) ↔
      post = b.result ∧ fn = pointer n := by
  rw [b.iff]
  constructor
  · intro eq
    obtain ⟨state,addr⟩ := WithStmt.read_out ((congrArg Subtype.val eq).trans b.answer_eq)
    exact ⟨Subtype.ext state,Subtype.ext (WithStmt.read_as r1015 rfl addr)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem Build.unique (b : Build st scope cmds source n) (other : Build st scope cmds source i) :
    i = n ∧ other.result = b.result := by
  have eq := (b.selected (cfg := {}) (cx := F.execution_ctx_initial_1 F.true_0)
    (post := other.result) (fn := pointer i)).mp other.run
  exact ⟨address_inj.mp (congrArg Subtype.val eq.2),eq.1⟩

theorem Build.no_seed (b : Build st scope cmds source n)
    (placed : Binding.Placed st scope cmds source i mid) :
    ¬Execution.Derives cfg (.expr st cx (create scope cmds source) (F.out_ter_2 mid fn)) := by
  intro run
  have same := (b.selected.mp run).1
  have old : i = n := index_inj.mp (placed.counter.counter.symm.trans b.placed.counter.counter)
  have step := placed.next.counter
  rw [same,b.nextIndex.counter] at step
  have bad := index_inj.mp step
  omega

theorem Build.payload_changed (b : Build st scope cmds source n) :
    getObj b.result.val (pointer n).val ≠ getObj b.base.val (pointer n).val := by
  intro same
  have length := b.own.1
  dsimp only [Property.readOwn] at length
  rw [same,(loaded b.placed).heap.found] at length
  cases length

theorem construct (state : StateOK st.val) (counter : Allocation st.val n)
    (chain : Chain st.val scope.val) (spelling : source.val = units w)
    (thrower : LiveAccessor st.val (some 73)) (cmds : List Param.Command) :
    ∃ b : Build st scope cmds source n,
      ∀ (cfg : Input) (caller : Ctx) (r : Out),
        Execution.Derives cfg (.expr st caller (create scope cmds source) r) ↔ r = b.answer := by
  obtain ⟨_,placed⟩ := Binding.place state counter chain spelling cmds
  obtain ⟨b,_⟩ := build placed thrower
  exact ⟨b,fun _ _ _ => b.iff⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.Build.selected
#print axioms JsProof.JSCert.Source.Creation.Build.unique
#print axioms JsProof.JSCert.Source.Creation.Build.no_seed
#print axioms JsProof.JSCert.Source.Creation.Build.payload_changed
#print axioms JsProof.JSCert.Source.Creation.construct
