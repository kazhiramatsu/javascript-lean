import JSourceCreationPlan
import JSourceEntering

/-! The result of function creation owns its prototype and the prototype
owns the backlink. The two inserted objects are the only heap changes.
All earlier values and captured environments remain live for entry. -/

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

theorem Build.footprint (b : Build st scope cmds source n) :
    Binding.Writes b.shell.val b.result.val n :=
  (b.attach.writes.trans b.blockCaller.writes).trans b.blockArguments.writes

theorem Build.keeps (b : Build st scope cmds source n) :
    Immutable.Keeps st b.result := by
  have allocated : Immutable.Keeps st b.base :=
    ⟨b.placed.state_ok,b.placed.growth,by
      rw [b.placed.result]
      exact (b.placed.counter.object_alloc _).2.2.2.2⟩
  have prepared : Immutable.Keeps b.measured b.prepare.store :=
    ⟨b.prepare.final,b.prepare.later,(b.prepare.alloc.object_alloc _).2.2.2.2⟩
  exact (((((allocated.trans b.length.keeps).trans prepared).trans b.backref.keeps).trans
    b.attach.keeps).trans b.blockCaller.keeps).trans b.blockArguments.keeps

theorem Build.nextIndex (b : Build st scope cmds source n) :
    Allocation b.result.val (n+2) :=
  b.footprint.next (b.backref.nextIndex (b.prepare.alloc.object_step WithStmt.shape))
    b.function.state

theorem Build.elsewhere (b : Build st scope cmds source n)
    (away : k ≠ ArgObject.addr n) (other : k ≠ ArgObject.addr (n+1)) :
    getObj b.result.val k = getObj st.val k := by
  rw [b.footprint.elsewhere _ away,b.backref.writes.elsewhere _ other]
  have previous := (b.prepare.alloc.object_alloc WithStmt.shape).2.2.2.1 k other
  refine previous.trans ((b.length.writes.elsewhere _ away).trans ?_)
  rw [b.placed.result]
  exact (b.placed.counter.object_alloc _).2.2.2.1 _ away

theorem Build.unchanged (b : Build st scope cmds source n) (live : IsObj (getObj st.val k)) :
    getObj b.result.val k = getObj st.val k := by
  have found := (b.placed.state.domain _).mp live
  exact b.elsewhere
    (fun eq => b.placed.counter.future_object (Nat.le_refl _) (by rw [eq] at found; exact found))
    (fun eq => b.placed.counter.future_object (Nat.le_succ _) (by rw [eq] at found; exact found))

theorem Build.slots (b : Build st scope cmds source n) :
    Binding.Slots (getObj b.result.val (pointer n).val) scope.val
      (Binding.functionBody cmds source).val := by
  have original := b.placed.slots
  rw [(loaded b.placed).heap.found] at original
  rw [b.function.heap.found]
  exact original.modified (fun _ => complete n)

theorem Build.own (b : Build st scope cmds source n) :
    let f := Property.readOwn b.result.val (pointer n).val
    let p := Property.readOwn b.result.val (pointer (n+1)).val
    f (.string StringBox.name) = some arity ∧
    f (.string prototypeKey) = some (link (n+1) false) ∧
    f (.string ArgObject.caller) = some Accessor.restricted ∧
    f (.string arguments) = some Accessor.restricted ∧
    p (.string constructorKey) = some (link n true) := by
  dsimp only [Property.readOwn]
  rw [b.function.heap.found,b.proto.heap.found]
  change (complete n).own _ = _ ∧ (complete n).own _ = _ ∧
    (complete n).own _ = _ ∧ (complete n).own _ = _ ∧ (prototype n).own _ = _
  unfold complete restricted linked sized prototype
  refine ⟨?_,?_,?_,Object.own_put _ _ _,Object.own_put _ _ _⟩
  · rw [Object.own_put_other _ (by decide +kernel),Object.own_put_other _ (by decide +kernel),
      Object.own_put_other _ (by decide +kernel),Object.own_put]
  · rw [Object.own_put_other _ (by decide +kernel),Object.own_put_other _ (by decide +kernel),
      Object.own_put]
  · rw [Object.own_put_other _ (by decide +kernel),Object.own_put]

theorem Build.ready (b : Build st scope cmds source n)
    (thrower : LiveAccessor st.val (some 73))
    (recv : Typed.Invariant.Value st.val recvArg.val)
    (actual : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) :
    Entering.Ready b.result (pointer n) scope recvArg cmds source vs := by
  obtain ⟨_,spelling⟩ := b.placed.spelling
  have growth := b.keeps.later
  exact ⟨b.function.state,b.slots,spelling.symm ▸ text_clean _,recv.later growth,
    growth.accessor _ thrower,actual.later growth,formatted⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.Build.footprint
#print axioms JsProof.JSCert.Source.Creation.Build.keeps
#print axioms JsProof.JSCert.Source.Creation.Build.nextIndex
#print axioms JsProof.JSCert.Source.Creation.Build.elsewhere
#print axioms JsProof.JSCert.Source.Creation.Build.unchanged
#print axioms JsProof.JSCert.Source.Creation.Build.slots
#print axioms JsProof.JSCert.Source.Creation.Build.own
#print axioms JsProof.JSCert.Source.Creation.Build.ready
