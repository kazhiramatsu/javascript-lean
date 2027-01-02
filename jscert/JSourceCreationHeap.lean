import JSourceCreationMethods

/-! Ordinary own-property creation with arbitrary internal slots.
Each change carries the corresponding define judgment for every input
configuration and caller, plus the actual frame of the single store. -/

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

structure Resident (st : St) (n : Nat) (o : Object) (label m : T) : Prop where
  state : StateOK st.val
  heap : HeapReplay.Ready st (pointer n) o label m
  defaults : Defaults m
  extensible : o.extensible = true

theorem resident (ok : StateOK st.val)
    (read : getObj st.val (pointer n).val = record o label m)
    (methods : Defaults m) (opened : o.extensible = true) :
    Resident st n o label m := by
  obtain ⟨i,a⟩ := ok.allocation
  have index : 0 < st.val.args.length := by
    obtain ⟨_,_,shape⟩ := a.layout
    rw [shape]
    exact Nat.zero_lt_succ _
  have key : Bound (st.val.atN 0) (pointer n).val := by
    by_cases present : Bound (st.val.atN 0) (pointer n).val
    · exact present
    have empty := getKey_missing (m := st.val.atN 0) (k := (pointer n).val) present (.fault "dangling")
    have falseEq := empty.symm.trans read
    cases falseEq
  have live := (ok.domain _).mpr key
  exact ⟨ok,⟨ok.clean,index,pointer_clean n,read,read ▸ live.clean⟩,methods,opened⟩

theorem Resident.move (h : Resident st n o label m) (ok : StateOK post.val)
    (same : getObj post.val (pointer n).val = getObj st.val (pointer n).val) :
    Resident post n o label m :=
  resident ok (same.trans h.heap.found) h.defaults h.extensible

theorem Resident.live (h : Resident st n o label m) :
    Typed.Invariant.Value st.val (ArgObject.addr n) := by
  apply Typed.Invariant.Value.object
  change IsObj (getObj st.val (pointer n).val)
  rw [h.heap.found]
  have clean := h.heap.valid
  simp only [record,T.ok,List.all_cons,List.all_nil,Bool.and_eq_true] at clean
  exact ⟨o,label,m,rfl,clean.2.1,clean.2.2.1⟩

theorem Resident.vacant (h : Resident st n o label m)
    (missing : o.own (.string w) = none) :
    Script.Global.Vacant st.val (pointer n).val w := by
  refine ⟨⟨pointer_clean _,⟨o,?_,missing⟩,?_⟩,?_⟩ <;> rw [h.heap.found]
  · rfl
  · exact h.defaults.own
  · exact h.defaults.property

structure Write (st post : St) (n : Nat) (w : Values.Text) (d : Descriptor) : Prop where
  frame : Property.Frame st post (pointer n) w
  response : ∀ cfg cx, Response cfg st cx (ArgObject.define n w d) (normalOut post.val yes)

theorem Resident.put (h : Resident st n o label m)
    (valid : w.Valid) (allowed : LiveDescriptor st.val d)
    (missing : o.own (.string w) = none) :
    ∃ post, Write st post n w d ∧ Resident post n (o.put (.string w) d) label m := by
  have frame := Property.Frame.descriptor h.heap valid h.state allowed
  refine ⟨h.heap.put valid d,⟨frame,?_⟩,frame.state,h.heap.afterPut valid d,h.defaults,h.extensible⟩
  intro cfg cx
  let term := F.spec_object_define_own_prop_4 (pointer n) (HeapReplay.key valid)
    (HeapReplay.fields d) F.false_0
  let reply := F.out_ter_2 (h.heap.put valid d) F.true_0
  have input : term.val = ArgObject.define n w d := ArgObject.request rfl rfl rfl
  have output : reply.val = normalOut (h.heap.put valid d).val yes := ArgObject.positive frame.state
  have exactRun : ∀ z, Execution.Derives cfg (.expr st cx term z) ↔ z = reply := fun _ =>
    FullDefine.ordinary (entry := d) h.heap h.state (h.vacant missing) h.defaults.define
      h.extensible valid (by rw [false_bit]; exact Binding.no_ok) rfl
  refine ⟨⟨term,reply,input,output,(exactRun _).mpr rfl⟩,?_⟩
  intro e out run code
  have eq : e = term := Subtype.ext (code.trans input.symm)
  rw [eq] at run
  rw [(exactRun _).mp run]
  exact output

theorem Write.keeps (h : Write st post n w d) : Immutable.Keeps st post :=
  ⟨h.frame.state,h.frame.later,h.frame.env⟩

theorem Write.writes (h : Write st post n w d) : Binding.Writes st.val post.val n :=
  ⟨h.frame.supply,h.frame.elsewhere⟩

theorem Write.nextIndex (h : Write st post n w d) (a : Allocation st.val i) :
    Allocation post.val i :=
  h.writes.next a h.frame.state

theorem Write.iff (h : Write st post n w d) (tree : e.val = ArgObject.define n w d) :
    Execution.Derives cfg (.expr st cx e out) ↔ out = F.out_ter_2 post F.true_0 := by
  rw [(h.response cfg cx).iff tree]
  have eq := ArgObject.positive h.frame.state
  exact ⟨fun hold => Subtype.ext (hold.trans eq.symm),fun hold => hold.symm ▸ eq⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.resident
#print axioms JsProof.JSCert.Source.Creation.Resident.move
#print axioms JsProof.JSCert.Source.Creation.Resident.live
#print axioms JsProof.JSCert.Source.Creation.Resident.vacant
#print axioms JsProof.JSCert.Source.Creation.Resident.put
#print axioms JsProof.JSCert.Source.Creation.Write.keeps
#print axioms JsProof.JSCert.Source.Creation.Write.writes
#print axioms JsProof.JSCert.Source.Creation.Write.nextIndex
#print axioms JsProof.JSCert.Source.Creation.Write.iff
