import JSourceBindingFresh

/-! The same function code can be looked up again by the continuation.
This applies to the actual post-state used by every binding derivation. -/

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
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {post : St} {n j count : Nat} {scope : E (.seq .t_env_loc)}
  {o : Objects.Object} {d : Objects.Descriptor} {word : Values.Text}
  {s t u x y z : T}

theorem Activation.first_write (h : Activation cfg st cx fn code l vs n mid post ready) :
    Edited st.val mid.val l (envDecl (Immutable.singleton (GuardInput.actual vs))) := by
  rw [h.first]
  exact h.initial.record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))

theorem Activation.fresh (h : Activation cfg st cx fn code l vs n mid post ready)
    (formatted : ArgObject.Formats vs.length) : FreshPair mid.val post.val n := by
  have edit := h.first_write
  have alloc : Allocation mid.val n := by
    obtain ⟨i,a⟩ := h.phases.second.allocation
    have eq : i = n := index_inj.mp (a.counter.symm.trans (edit.clock.trans h.counter.counter))
    exact eq ▸ a
  have start : ArgObject.Begin mid.val n :=
    ⟨h.phases.second,alloc,edit.later.accessor _ h.initial.thrower⟩
  have live := h.phases.actual.later edit.later
  have input := ArgObject.inputs h.phases.second (h.initial.context.later edit.later) live
  exact creation_frame input h.phases.valid start live rfl formatted h.factory.creates

theorem Activation.footprint (h : Activation cfg st cx fn code l vs n mid post ready)
    (formatted : ArgObject.Formats vs.length) : FreshPair st.val ready.val n := by
  have fresh := h.fresh formatted
  exact ⟨h.change.clock.trans fresh.clock,(h.change.read _).trans fresh.empty_map,
    fun k ne away => (h.change.read _).trans ((fresh.other k ne away).trans (h.first_write.read _))⟩

theorem Activation.elsewhere (h : Activation cfg st cx fn code l vs n mid post ready)
    (formatted : ArgObject.Formats vs.length) (live : IsObj (getObj st.val ptr)) :
    getObj ready.val ptr = getObj st.val ptr := by
  have present := (h.phases.initial.domain ptr).mp live
  exact (h.footprint formatted).other ptr
    (fun eq => h.counter.future_object (Nat.le_refl _) (by rw [eq] at present; exact present))
    (fun eq => h.counter.future_object (Nat.le_succ _) (by rw [eq] at present; exact present))

theorem Activation.preserve {capture function : T}
    (h : Activation cfg st cx fn code l vs n mid post ready)
    (formatted : ArgObject.Formats vs.length)
    (links : Slots (getObj st.val ptr) capture function) :
    Slots (getObj ready.val ptr) capture function := by
  rw [h.elsewhere formatted links.object]
  exact links

theorem Activation.other_record (h : Activation cfg st cx fn code l vs n mid post ready)
    (different : x ≠ l) : getKey (ready.val.atN 1) x = getKey (st.val.atN 1) x := by
  rw [h.environments]
  exact getKey_other h.counter.environments.1 different _ _

theorem Activation.result (h : Activation cfg st cx fn code l vs n mid post ready)
    (formatted : ArgObject.Formats vs.length) : Allocation ready.val (n+2) := by
  obtain ⟨i,a⟩ := h.phases.final.allocation
  have eq : i = n+2 := index_inj.mp (a.counter.symm.trans (h.footprint formatted).clock)
  exact eq ▸ a

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Activation.first_write
#print axioms JsProof.JSCert.Source.Binding.Activation.fresh
#print axioms JsProof.JSCert.Source.Binding.Activation.footprint
#print axioms JsProof.JSCert.Source.Binding.Activation.elsewhere
#print axioms JsProof.JSCert.Source.Binding.Activation.preserve
#print axioms JsProof.JSCert.Source.Binding.Activation.other_record
#print axioms JsProof.JSCert.Source.Binding.Activation.result
