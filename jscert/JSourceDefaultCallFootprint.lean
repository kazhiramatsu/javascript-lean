import JSourceDefaultCallCommands

/-! The complete footprint of a call. There is a new local environment
at n, an arguments object at n+1 and the map object at n+2. All other
objects and all prior environment records can still be read verbatim.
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

open Script.Global (arguments)

structure Footprint (s t : T) (n : Nat) (vs : List Flow.Val) (v : Flow.Val) : Prop where
  initial : Allocation s n
  final : Allocation t (n+3)
  later : Later s t
  pair : Binding.FreshPair s t (n+1)
  contents : ArgObject.Contents t (n+1) vs
  other : ∀ q, q ≠ index n → getKey (t.atN 1) q = getKey (s.atN 1) q
  args : getKey ((getKey (t.atN 1) (index n)).atN 0) (units arguments) =
    Concrete.pair Immutable.fixed (ArgObject.addr (n+1))
  parameter : getKey ((getKey (t.atN 1) (index n)).atN 0) GuardInput.key =
    Concrete.pair (mode false) (.val v)

theorem Footprint.read (h : Footprint s t n vs v) (live : Bound (s.atN 0) x) :
    getObj t x = getObj s x := by
  apply h.pair.other
  · exact fun eq => h.initial.future_object (Nat.le_succ _) (by rw [eq] at live; exact live)
  · exact fun eq => h.initial.future_object (Nat.le_add_right n 2) (by rw [eq] at live; exact live)

theorem Footprint.environment (h : Footprint s t n vs v) (live : Bound (s.atN 1) x) :
    getKey (t.atN 1) x = getKey (s.atN 1) x :=
  h.other x (fun eq => h.initial.future_env (Nat.le_refl _) (by rw [eq] at live; exact live))

theorem Footprint.changed (h : Footprint s t n vs v) : s ≠ t := by
  intro eq
  have clock := h.final.counter
  rw [← eq,h.initial.counter] at clock
  have bad := index_inj.mp clock
  omega

theorem parameter (slot : Param.Slot st cx v) (first : (cx.val.atN 0).args = l :: xs) :
    getKey ((getKey (st.val.atN 1) l).atN 0) GuardInput.key = Concrete.pair (mode false) (.val v) := by
  obtain ⟨q,_,_,front,cell⟩ := slot.first
  have eq : q = l := (List.cons.inj (front.symm.trans first)).1
  subst q
  rw [cell.hit]
  exact cell.value_at

theorem footprint (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (complete : Binding.Complete cfg ready cx cmds vs after) :
    Footprint st.val after.val n vs (Param.result cmds vs) := by
  have body := body_frame entry complete
  have changed := entry.binding.footprint entry.input.formatted
  have live := entry.layout.growth.trans (entry.binding.first_write.later.trans
    (entry.binding.keeps.later.trans (entry.binding.change.later.trans complete.sequence.effect.frame)))
  obtain ⟨_,first⟩ := entry.binding.initial.lexical
  have next : Allocation after.val (n+3) := by
    obtain ⟨i,alloc⟩ := complete.sequence.effect.final.allocation
    have same := index_inj.mp (alloc.counter.symm.trans (body.clock.trans entry.next.counter))
    exact same ▸ alloc
  refine ⟨entry.layout.allocation,next,live,?_,?_,?_,?_,parameter complete.stored first⟩
  · refine ⟨next.counter,?_,?_⟩
    · rw [getObj,body.heap]
      exact changed.empty_map
    · intro k ne away
      unfold getObj
      rw [body.heap,←entry.layout.heap]
      exact changed.other k ne away
  · rw [ArgObject.Contents,getObj,body.heap]
    exact entry.binding.contents
  · intro k ne
    rw [body.other k ne,entry.environments,getKey_other entry.layout.allocation.environments.1 ne]
  · exact (body.cell _ (Ne.symm Immutable.distinct)).trans entry.binding.lookup

theorem Called.footprint (h : Called cfg st fn scope recv cmds source vs after)
    (allocation : Allocation st.val n) :
    Footprint st.val after.val n vs (Param.result cmds vs) := by
  obtain ⟨j,_,_,_,_,_,_,entry,complete⟩ := h
  have same : j = n := index_inj.mp (entry.layout.allocation.counter.symm.trans allocation.counter)
  subst j
  exact DefaultCall.footprint entry complete

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.Footprint.read
#print axioms JsProof.JSCert.Source.DefaultCall.Footprint.environment
#print axioms JsProof.JSCert.Source.DefaultCall.Footprint.changed
#print axioms JsProof.JSCert.Source.DefaultCall.parameter
#print axioms JsProof.JSCert.Source.DefaultCall.footprint
#print axioms JsProof.JSCert.Source.DefaultCall.Called.footprint
