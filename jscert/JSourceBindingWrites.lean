import JSourceBindingRun

/-!
Between allocation events, the strict arguments algorithm changes one
object.  We track every other address and the next allocation index.
-/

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

structure Writes (s t : T) (n : Nat) : Prop where
  supply : t.atN 2 = s.atN 2
  elsewhere : ∀ k, k ≠ ArgObject.addr n → getObj t k = getObj s k

theorem Writes.refl (s : T) (n : Nat) : Writes s s n :=
  ⟨rfl,fun _ _ => rfl⟩

theorem Writes.trans (a : Writes s t n) (b : Writes t u n) : Writes s u n :=
  ⟨b.supply.trans a.supply,fun k ne => (b.elsewhere k ne).trans (a.elsewhere k ne)⟩

theorem Writes.next (h : Writes s t n) (alloc : Allocation s j) (ok : StateOK t) :
    Allocation t j := by
  obtain ⟨i,ready⟩ := ok.allocation
  have eq : i = j := index_inj.mp (ready.counter.symm.trans (h.supply.trans alloc.counter))
  exact eq ▸ ready

theorem writes (layout : ArgObject.Layout st n o)
    (valid : word.Valid) (live : LiveDescriptor st.val d) :
    Writes st.val (layout.heap.put valid d).val n :=
  let frame := Property.Frame.descriptor layout.heap valid layout.state live
  ⟨frame.supply,frame.elsewhere⟩

theorem restrict_access (layout : ArgObject.Layout st n o) :
    Writes st.val layout.final.val n :=
  (writes layout ArgObject.caller_ok layout.protected).trans
    (writes layout.caller_set ArgObject.callee_ok layout.caller_set.protected)

theorem write_length (a : ArgObject.Begin st.val n) (count : Nat) :
    Writes a.store.val (a.withSize count).val n :=
  writes (d := ArgObject.size count) a.layout StringBox.name_valid trivial

theorem writes_indices (h : ArgObject.Inputs ns args scope)
    (layout : ArgObject.Layout st n o) (live : Formal.Values st.val vs)
    (actual : args.val = Formal.argv vs) (upto : count ≤ vs.length)
    (formatted : ArgObject.Formats count) (free : ArgObject.Free o count) :
    ∃ post : St, ArgObject.Layout post n (ArgObject.fill vs count o) ∧
      Writes st.val post.val n ∧ Response cfg st cx (ArgObject.loop n j count ns args scope)
        (normalOut post.val emptyRV) := by
  induction count generalizing st o with
  | zero => exact ⟨st,layout,.refl _ _,h.stop layout.state⟩
  | succ i ih =>
    have less : i < vs.length := upto
    let v := ArgObject.atIndex vs i
    have picked : vs[i]? = some v := ArgObject.at_some less
    have hit : args.val.args[i]? = some (.val v) := by
      rw [actual]
      change (vs.map T.val)[i]? = _
      rw [List.getElem?_map,picked]
      rfl
    have item := live v (List.mem_of_getElem? picked)
    have valid := NumberInput.valid i
    have safe : LiveDescriptor st.val (.fresh v) := item.linked
    have write := layout.write (cfg := cfg) (cx := cx) valid safe (free _ (Nat.lt_succ_self i))
    obtain ⟨memory,keep⟩ := layout.stored valid safe
    have shape : ArgObject.Layout (layout.heap.put valid (.fresh v)) n (ArgObject.add o vs i) := memory
    obtain ⟨last,done,frames,tail⟩ := ih shape (live.later keep.later)
      (Nat.le_of_lt less) (fun _ before => formatted _ (Nat.lt_succ_of_lt before))
      (ArgObject.add_free vs free)
    exact ⟨last,done,(writes layout valid safe).trans frames,
      h.item memory.state item hit (formatted _ (Nat.lt_succ_self i)) write tail⟩

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Writes.refl
#print axioms JsProof.JSCert.Source.Binding.Writes.trans
#print axioms JsProof.JSCert.Source.Binding.Writes.next
#print axioms JsProof.JSCert.Source.Binding.writes
#print axioms JsProof.JSCert.Source.Binding.restrict_access
#print axioms JsProof.JSCert.Source.Binding.write_length
#print axioms JsProof.JSCert.Source.Binding.writes_indices
