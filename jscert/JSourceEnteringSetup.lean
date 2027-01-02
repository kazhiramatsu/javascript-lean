import JSourceEnteringFrame
import JSourceBindingFootprint

/-! Strict call inputs and their constructed activation. The original
function's code and scope are checked on the actual object. Its captured
environment is live by the input heap invariant. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Entering

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st fresh mid post ready : St} {cx caller : Ctx}
  {scope lex : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e k : Expression} {args : E (.seq .t_value)} {out : E .t_out}

structure Ready (st : St) (fn : E .t_object_loc) (scope : Local.Path) (recvArg : E .t_value)
    (cmds : List Param.Command) (source : E .t_string) (vs : List Flow.Val) : Prop where
  state : StateOK st.val
  slots : Binding.Slots (getObj st.val fn.val) scope.val (Binding.functionBody cmds source).val
  text : source.val.ok = true
  receiver : Typed.Invariant.Value st.val recvArg.val
  thrower : LiveAccessor st.val (some 73)
  actual : Formal.Values st.val vs
  formatted : ArgObject.Formats vs.length

theorem Ready.live (h : Ready st fn scope recvArg cmds source vs) :
    Bound (st.val.atN 0) fn.val :=
  (h.state.domain _).mp h.slots.object

theorem Ready.location (h : Ready st fn scope recvArg cmds source vs) :
    ∃ i, fn.val = loc i := by
  obtain ⟨_,a⟩ := h.state.allocation
  rcases a.objectKeys _ h.live with ⟨i,_,eq⟩ | ⟨i,_,_,eq⟩
  · exact ⟨i,eq⟩
  · exact ⟨i + 65536,eq⟩

theorem Ready.valid (h : Ready st fn scope recvArg cmds source vs) : fn.val.ok = true := by
  obtain ⟨_,eq⟩ := h.location
  rw [eq]
  simp [loc,T.ok]

theorem Ready.captured (h : Ready st fn scope recvArg cmds source vs) :
    Chain st.val scope.val := by
  rcases (h.state.objects _ h.live).scope with missing | ⟨lexical,found,live⟩
  · rw [h.slots.scope] at missing
    exact ((by decide : ("Some" : String) ≠ "None") (T.node.inj missing).1).elim
  · rw [h.slots.scope] at found
    have eq : scope.val = lexical := (List.cons.inj (T.node.inj found).2).1
    exact eq.symm ▸ live

theorem Ready.body (h : Ready st fn scope recvArg cmds source vs) {bd : E .t_funcbody} :
    holds (F.object_method_4 F.object_code__0 st fn (F.Some_1 bd)) ↔
      bd = Binding.functionBody cmds source := by
  rw [h.slots.read_body h.state h.valid (Binding.function_ok cmds h.text)]
  exact ⟨Subtype.ext,fun e => e ▸ rfl⟩

theorem Ready.readScope (h : Ready st fn scope recvArg cmds source vs) {capture : Local.Path} :
    holds (F.object_method_4 F.object_scope__0 st fn (F.Some_1 capture)) ↔ capture = scope := by
  rw [h.slots.read_scope h.state h.valid (h.captured.clean h.state)]
  exact ⟨Subtype.ext,fun e => e ▸ rfl⟩

structure Entry (cfg : Input) (st : St) (fn : E .t_object_loc) (scope : Local.Path)
    (recvArg : E .t_value) (cmds : List Param.Command) (source : E .t_string)
    (vs : List Flow.Val) (n : Nat) (lex : Local.Path) (fresh : St) (cx : Ctx)
    (mid post ready : St) : Prop where
  input : Ready st fn scope recvArg cmds source vs
  layout : Layout st scope recvArg n lex fresh cx
  binding : Binding.Activation cfg fresh cx fn (Binding.code cmds) (index n) vs
    (n + 1) mid post ready

theorem Ready.atCounter (h : Ready st fn scope recvArg cmds source vs) (cfg : Input)
    (counter : Allocation st.val n) :
    ∃ lex fresh cx mid post ready, Entry cfg st fn scope recvArg cmds source vs
      n lex fresh cx mid post ready := by
  obtain ⟨lex,fresh,cx,layout⟩ := openFrame h.state h.captured h.receiver h.thrower counter
  obtain ⟨i,post,ready,activation⟩ := layout.frame.activate (fn := fn) (code := Binding.code cmds)
    cfg h.valid (h.slots.transfer layout.heap).formal (Binding.declarations cmds)
      (h.actual.later layout.growth) h.formatted
  have eq : i = n + 1 := index_inj.mp (activation.counter.counter.symm.trans layout.next.counter)
  subst i
  exact ⟨lex,fresh,cx,_,post,ready,h,layout,activation⟩

theorem Ready.start (h : Ready st fn scope recvArg cmds source vs) (cfg : Input) :
    ∃ n lex fresh cx mid post ready, Entry cfg st fn scope recvArg cmds source vs
      n lex fresh cx mid post ready := by
  obtain ⟨n,counter⟩ := h.state.allocation
  exact ⟨n,h.atCounter cfg counter⟩

theorem Entry.unchanged (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    {ptr : T} (live : IsObj (getObj st.val ptr)) :
    getObj ready.val ptr = getObj st.val ptr := by
  have same : getObj fresh.val ptr = getObj st.val ptr := by rw [getObj,h.layout.heap]; rfl
  exact (h.binding.elsewhere h.input.formatted (same.symm ▸ live)).trans same

theorem Entry.slots (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready) :
    Binding.Slots (getObj ready.val fn.val) scope.val (Binding.functionBody cmds source).val :=
  h.binding.preserve h.input.formatted (h.input.slots.transfer h.layout.heap)

theorem Entry.next (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready) :
    Allocation ready.val (n + 3) :=
  h.binding.result h.input.formatted

theorem Entry.environments (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready) :
    ready.val.atN 1 = putKey (st.val.atN 1) (index n) (envDecl (Binding.cells vs (n + 1))) := by
  rw [h.binding.environments,h.layout.store]
  obtain ⟨_,_,shape⟩ := h.layout.allocation.layout
  rw [shape]
  exact Catch.put_twice _ _ _ _

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.Ready.live
#print axioms JsProof.JSCert.Source.Entering.Ready.location
#print axioms JsProof.JSCert.Source.Entering.Ready.valid
#print axioms JsProof.JSCert.Source.Entering.Ready.captured
#print axioms JsProof.JSCert.Source.Entering.Ready.body
#print axioms JsProof.JSCert.Source.Entering.Ready.readScope
#print axioms JsProof.JSCert.Source.Entering.Ready.atCounter
#print axioms JsProof.JSCert.Source.Entering.Ready.start
#print axioms JsProof.JSCert.Source.Entering.Entry.unchanged
#print axioms JsProof.JSCert.Source.Entering.Entry.slots
#print axioms JsProof.JSCert.Source.Entering.Entry.next
#print axioms JsProof.JSCert.Source.Entering.Entry.environments
