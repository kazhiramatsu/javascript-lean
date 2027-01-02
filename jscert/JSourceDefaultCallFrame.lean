import JSourceDefaultCallInvoke

/-!
Only the parameter cell can change during the body. This also covers
the loop update on the continue path, and excludes writes when the
initial test fails. Silence of the object heap is an equality of heaps.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}
  {u t d l : T} {xs : List T}

structure Frame (s t l : T) : Prop where
  heap : t.atN 0 = s.atN 0
  clock : t.atN 2 = s.atN 2
  other : ∀ q, q ≠ l → getKey (t.atN 1) q = getKey (s.atN 1) q
  cell : ∀ k, k ≠ GuardInput.key →
    getKey ((getKey (t.atN 1) l).atN 0) k = getKey ((getKey (s.atN 1) l).atN 0) k

theorem Frame.refl (s l : T) : Frame s s l :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.trans (a : Frame s t l) (b : Frame t u l) : Frame s u l :=
  ⟨b.heap.trans a.heap,b.clock.trans a.clock,
    fun q ne => (b.other q ne).trans (a.other q ne),
    fun k ne => (b.cell k ne).trans (a.cell k ne)⟩

theorem Frame.write (record : Local.Record s l d) (x : T) :
    Frame s (storeValue s l d GuardInput.key false x) l := by
  have edit := record.edited GuardInput.key (mode false) x
  obtain ⟨_,allocation⟩ := record.state.allocation
  refine ⟨edit.objects,edit.clock,fun _ ne => edit.other allocation ne,?_⟩
  intro k ne
  unfold storeValue
  rw [edit.written,record.hit]
  exact getKey_other record.bindings.unique ne _ _

theorem write (slot : Param.Slot st cx v) (first : (cx.val.atN 0).args = l :: xs)
    (cfg : Input) (b : Bool) :
    ∃ t, ForLoop.SetBit cfg st cx Param.key b t ∧ Param.Slot t cx (Flow.flag b) ∧
      Frame st.val t.val l := by
  obtain ⟨q,tail,_,front,cell⟩ := slot.first
  have eq : q = l := (List.cons.inj (front.symm.trans first)).1
  subst q
  obtain ⟨t,put,updated,next⟩ := ForLoop.set_cell (key := Param.key) (execution_projects cfg)
    cell slot.context slot.strict front b
  refine ⟨t,put,⟨slot.context.later put.assignment.frame,slot.strict,l,tail,_,front,next⟩,?_⟩
  rw [updated]
  exact Frame.write cell.toRecord _

theorem reset (slot : Param.Slot st cx v) (first : (cx.val.atN 0).args = l :: xs)
    (cfg : Input) (jump : Bool) :
    ∃ t, Param.Slot t cx (Param.after v) ∧ Frame st.val t.val l ∧
      Effect cfg st.val cx.val (Param.loop jump false).val t.val (Concrete.result "normal") := by
  obtain ⟨t,next,eff⟩ := Param.reset_effect slot cfg jump
  refine ⟨t,next,?_,eff⟩
  have same : ∀ {endState : St}, Switch.Exact cfg st cx (Param.loop jump false)
      (ForLoop.Reference.consumed endState) → endState.val = t.val := by
    intro finish ran
    exact (normal_stored (eff.execution_iff.mp (Control.run ran.run))).1
  cases bit : Flow.truth v with
  | false =>
    have eq := same (Param.enter jump false (Param.exit slot cfg bit jump false))
    rw [← eq]
    exact Frame.refl _ _
  | true =>
    obtain ⟨u,set,last,frame⟩ := write slot first cfg false
    have eq := same (Param.enter jump false
      ((Param.turn slot bit set jump).prepend (Param.exit last cfg rfl jump false)))
    rw [← eq]
    exact frame

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.Frame.refl
#print axioms JsProof.JSCert.Source.DefaultCall.Frame.trans
#print axioms JsProof.JSCert.Source.DefaultCall.Frame.write
#print axioms JsProof.JSCert.Source.DefaultCall.write
#print axioms JsProof.JSCert.Source.DefaultCall.reset
