import JSourceBindingWrites

/-! The arguments object and its parameter-map object are the only
new allocations. The separate map remains empty in the strict branch. -/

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

structure FreshPair (s t : T) (n : Nat) : Prop where
  clock : t.atN 2 = index (n + 2)
  empty_map : getObj t (ArgObject.addr (n+1)) = WithStmt.shape
  other : ∀ k, k ≠ ArgObject.addr n → k ≠ ArgObject.addr (n+1) → getObj t k = getObj s k

theorem fresh_pair (start : ArgObject.Begin st.val n)
    (size : Writes start.store.val mid.val n) (map : WithStmt.Prepared mid.val (n+1))
    (last : Writes map.store.val post.val n) :
    FreshPair st.val post.val n := by
  have begun := start.alloc.object_alloc ArgObject.shape
  obtain ⟨_,next,created,rest,_⟩ := map.alloc.object_alloc WithStmt.shape
  refine ⟨last.supply.trans next.counter,?_,?_⟩
  · have ne : ArgObject.addr (n + 1) ≠ ArgObject.addr n :=
      fun eq => Nat.succ_ne_self n (address_inj.mp eq)
    exact (last.elsewhere _ ne).trans created
  · intro k ne away
    exact (last.elsewhere k ne).trans ((rest k away).trans
      ((size.elsewhere k ne).trans (begun.2.2.2.1 k ne)))

theorem fresh_create (h : ArgObject.Inputs ns args scope)
    (valid : fn.val.ok = true) (start : ArgObject.Begin st.val n)
    (live : Formal.Values st.val vs) (actual : args.val = Formal.argv vs)
    (formatted : ArgObject.Formats vs.length) :
    ∃ post : St, FreshPair st.val post.val n ∧
      Response cfg st cx (ArgObject.create fn ns args scope)
        (normalOut post.val (ArgObject.addr n)) := by
  obtain ⟨sized,keep,_⟩ := start.length (cfg := cfg) (cx := cx) vs.length
  have length := write_length start vs.length
  have map : WithStmt.Prepared (start.withSize vs.length).val (n+1) :=
    ⟨sized.state,length.next start.next sized.state⟩
  obtain ⟨_,opened,stable⟩ := sized.mapping map
  obtain ⟨mid,layout,frame,walk⟩ :=
    writes_indices (cfg := cfg) (cx := cx) (j := n+1) h opened
      (live.later (keep.later.trans stable.later)) actual (Nat.le_refl _)
      formatted (ArgObject.sized_free _)
  have mapped := h.map_reply map actual walk
  exact ⟨layout.final,fresh_pair start length map (frame.trans (restrict_access layout)),
    h.create_reply valid start actual (h.prepare_reply valid sized.state mapped layout)⟩

theorem response_state (a : Response cfg st cx x (normalOut s y))
    (b : Response cfg st cx x (normalOut t z)) : s = t := by
  obtain ⟨e,out,tree,eq,run⟩ := a.existsRun
  have same := eq.symm.trans (b.force run tree)
  exact congrArg (fun (o : T) => o.atN 0) same

theorem creation_frame (h : ArgObject.Inputs ns args scope)
    (valid : fn.val.ok = true) (start : ArgObject.Begin st.val n)
    (live : Formal.Values st.val vs) (actual : args.val = Formal.argv vs)
    (formatted : ArgObject.Formats vs.length)
    (act : Response cfg st cx (ArgObject.create fn ns args scope) (normalOut post.val y)) :
    FreshPair st.val post.val n := by
  obtain ⟨_,kept,proof⟩ := fresh_create (cfg := cfg) (cx := cx) h valid start live actual formatted
  exact response_state proof act ▸ kept

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.fresh_pair
#print axioms JsProof.JSCert.Source.Binding.fresh_create
#print axioms JsProof.JSCert.Source.Binding.response_state
#print axioms JsProof.JSCert.Source.Binding.creation_frame
