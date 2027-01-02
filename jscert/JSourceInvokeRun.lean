import JSourceInvokeFresh

/-! Concrete calls with any bounded number of freshly allocated object
literals. The final heap contains the function, its linked prototype,
each operand, and the local activation with an exact arguments object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}

structure ObjectsCall (cfg : Input) (cx : Ctx)
    {st : St} {scope : Local.Path} {cmds : List Param.Command} {source : E .t_string}
    {n : Nat} (b : Creation.Build st scope cmds source n) (count : Nat)
    (post after : St) : Prop where
  operands : Batch b.result (n+2) count post
  session : Session cfg cx b (literals count) post (addresses (n+2) count) after

variable {count : Nat}
variable {b : Creation.Build st scope cmds source n}

theorem objects (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (cfg : Input) (count : Nat) (small : count ≤ 10^10) :
    ∃ post after, ObjectsCall cfg cx b count post after := by
  obtain ⟨post,ordered,steps⟩ := allocate b.function.state b.nextIndex
    (context.later b.keeps.later) cfg count
  have same := steps.old (pointer n).val ((b.function.state.domain _).mp b.slots.object)
  obtain ⟨after,session⟩ := start b context capture ordered same (by simpa [literals] using small)
  exact ⟨post,after,steps,session⟩

theorem ObjectsCall.footprint (h : ObjectsCall cfg cx b count post after) :
    DefaultCall.Footprint post.val after.val (n+2+count) (addresses (n+2) count)
      (Param.result cmds (addresses (n+2) count)) :=
  h.session.called.footprint h.operands.next

theorem ObjectsCall.read (h : ObjectsCall cfg cx b count post after)
    (live : IsObj (getObj b.result.val x)) : getObj after.val x = getObj b.result.val x := by
  have eq := h.operands.old x ((b.function.state.domain _).mp live)
  exact (h.session.read (eq.symm ▸ live)).trans eq

theorem ObjectsCall.previous (h : ObjectsCall cfg cx b count post after) :
    (∀ key, Bound (st.val.atN 0) key → getObj after.val key = getObj st.val key) ∧
    (∀ key, Bound (st.val.atN 1) key →
      getKey (after.val.atN 1) key = getKey (st.val.atN 1) key) := by
  constructor
  · intro key bound
    have live := (b.placed.state.domain _).mpr bound
    have same := b.unchanged live
    exact (h.read (same.symm ▸ live)).trans same
  · intro key bound
    have same := h.operands.environments.trans b.keeps.environments
    rw [h.footprint.environment (by rw [same]; exact bound),same]

theorem ObjectsCall.closure (h : ObjectsCall cfg cx b count post after) :
    Creation.Resident after n (Creation.complete n) (text "Function")
      (Creation.methods scope cmds source) ∧
    Creation.Resident after (n+1) (Creation.prototype n) Creation.protoLabel nilV := by
  have ok := h.session.called.final.1
  refine ⟨b.function.move ok (h.read b.slots.object),b.proto.move ok (h.read ?_)⟩
  rw [b.proto.heap.found]
  exact ⟨_,_,_,rfl,text_clean _,Catch.nil_ok⟩

theorem ObjectsCall.actual (h : ObjectsCall cfg cx b count post after) (within : i < count) :
    getObj after.val (ArgObject.addr (n+2+i)) = WithStmt.shape ∧
    Property.readOwn after.val (ArgObject.addr (n+2+count+1)) (.string (ByteIndex.digits i)) =
      some (.fresh (fresh (n+2+i))) := by
  have allocated := h.operands.objects i within
  have live : IsObj (getObj post.val (ArgObject.addr (n+2+i))) := by
    rw [allocated]
    exact (WithStmt.shape_fresh b.function.state b.nextIndex).live
  exact ⟨(h.session.read live).trans allocated,h.session.argument h.operands.next
    (addresses_at _ within)⟩

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.objects
#print axioms JsProof.JSCert.Source.Invoke.ObjectsCall.footprint
#print axioms JsProof.JSCert.Source.Invoke.ObjectsCall.read
#print axioms JsProof.JSCert.Source.Invoke.ObjectsCall.previous
#print axioms JsProof.JSCert.Source.Invoke.ObjectsCall.closure
#print axioms JsProof.JSCert.Source.Invoke.ObjectsCall.actual
