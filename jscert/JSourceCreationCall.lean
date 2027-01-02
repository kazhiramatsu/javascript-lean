import JSourceCreationResult
import JSourceDefaultCallFootprint

/-! Compose the constructor and [[Call]] through their actual intermediate
heap and address. This is a pair of original expression judgments. It
does not prescribe an evaluation order for computing the call arguments. -/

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

variable {after : St} {args : E (.seq .t_value)} {v : Flow.Val}

def Compose (cfg : Input) (st : St) (caller : Ctx) (factory : Expression)
    (recvArg : E .t_value) (args : E (.seq .t_value)) (out : Out) : Prop :=
  ∃ (created : St) (ptr : E .t_object_loc),
    Execution.Derives cfg (.expr st caller factory (F.out_ter_2 created ptr)) ∧
    Execution.Derives cfg (.expr created caller (F.spec_call_3 ptr recvArg args) out)

theorem Build.compose (b : Build st scope cmds source n) :
    Compose cfg st cx (create scope cmds source) recvArg args out ↔
      Execution.Derives cfg (.expr b.result cx (F.spec_call_3 (pointer n) recvArg args) out) := by
  constructor
  · rintro ⟨created,p,first,second⟩
    obtain ⟨same,addr⟩ := b.selected.mp first
    rw [same,addr] at second
    exact second
  · exact fun child => ⟨b.result,pointer n,b.run,child⟩

theorem Build.invoke (b : Build st scope cmds source n)
    (thrower : LiveAccessor st.val (some 73)) (recv : Typed.Invariant.Value st.val recvArg.val)
    (actual : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) (cfg : Input) :
    ∃ after, DefaultCall.Called cfg b.result (pointer n) scope recvArg cmds source vs after :=
  DefaultCall.start (b.ready thrower recv actual formatted) cfg

theorem Build.returns (b : Build st scope cmds source n)
    (called : DefaultCall.Called cfg b.result (pointer n) scope recvArg cmds source vs after)
    (values : args.val = Formal.argv vs) :
    Compose cfg st cx (create scope cmds source) recvArg args out ↔
      out.val = DefaultCall.answer after (Param.result cmds vs) :=
  b.compose.trans (called.iff values)

theorem Build.flow (b : Build st scope cmds source n)
    (called : DefaultCall.Called cfg b.result (pointer n) scope recvArg cmds source vs after)
    (cx : Ctx) (values : args.val = Formal.argv vs) (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs) s q t ↔
      ∃ (v : Flow.Val) (out : Out),
        Compose cfg st cx (create scope cmds source) recvArg args out ∧
          out.val = DefaultCall.answer after v ∧ q = .ok v ∧ t = s := by
  refine (called.flow cx values s t q).trans ?_
  constructor
  · rintro ⟨v,o,run,rest⟩
    exact ⟨v,o,b.compose.mpr run,rest⟩
  · rintro ⟨v,o,run,rest⟩
    exact ⟨v,o,b.compose.mp run,rest⟩

theorem Build.after_call (b : Build st scope cmds source n)
    (called : DefaultCall.Called cfg b.result (pointer n) scope recvArg cmds source vs after) :
    Allocation after.val (n+5) ∧ Later st.val after.val ∧
      (∀ key, Bound (st.val.atN 0) key → getObj after.val key = getObj st.val key) ∧
      (∀ key, Bound (st.val.atN 1) key →
        getKey (after.val.atN 1) key = getKey (st.val.atN 1) key) ∧
      Resident after n (complete n) (text "Function") (methods scope cmds source) ∧
      Resident after (n+1) (prototype n) protoLabel nilV := by
  have frame := called.footprint b.nextIndex
  have preserved : ∀ key, IsObj (getObj b.result.val key) →
      getObj after.val key = getObj b.result.val key :=
    fun key live => frame.read ((b.function.state.domain key).mp live)
  refine ⟨frame.final,b.keeps.later.trans frame.later,?_,?_,?_,?_⟩
  · intro key bound
    have live := (b.placed.state.domain _).mpr bound
    have same := b.unchanged live
    exact (preserved key (same.symm ▸ live)).trans same
  · intro key bound
    have present : Bound (b.result.val.atN 1) key := by rw [b.keeps.environments]; exact bound
    rw [frame.environment present,b.keeps.environments]
  · exact b.function.move called.final.1 (preserved _ b.slots.object)
  · apply b.proto.move called.final.1
    apply preserved
    rw [b.proto.heap.found]
    exact ⟨_,_,_,rfl,text_clean _,Catch.nil_ok⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.Build.compose
#print axioms JsProof.JSCert.Source.Creation.Build.invoke
#print axioms JsProof.JSCert.Source.Creation.Build.returns
#print axioms JsProof.JSCert.Source.Creation.Build.flow
#print axioms JsProof.JSCert.Source.Creation.Build.after_call
