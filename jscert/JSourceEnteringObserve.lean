import JSourceEnteringInitial

/-! Observations of strict entry. For fixed inputs the nested allocations,
the new context and every intermediate state are unique. In the omitted
argument example, this remains undefined and the pre-binding heap cannot
be reported by the read. -/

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

theorem Entry.unique (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    {path : Local.Path} {u v w z : St} {inner : Ctx}
    (g : Entry cfg st fn scope recvArg cmds source vs i path u inner v w z) :
    i = n ∧ path = lex ∧ u = fresh ∧ inner = cx ∧ v = mid ∧ w = post ∧ z = ready := by
  have count : i = n := index_inj.mp
    (g.layout.allocation.counter.symm.trans h.layout.allocation.counter)
  subst i
  obtain ⟨samePath,sameHeap⟩ := h.layout.unique g.layout.allocated
  subst path u
  have sameContext : inner = cx := g.layout.context.trans h.layout.context.symm
  have sameWrite : v = mid := Subtype.ext (g.binding.first.trans h.binding.first.symm)
  subst inner v
  have argsEq : h.input.actual.terms.val = Formal.argv vs := rfl
  have sameObject : F.out_ter_2 w (WithStmt.pointer (n+1)) =
      F.out_ter_2 post (WithStmt.pointer (n+1)) :=
    (h.binding.creation argsEq).mp ((g.binding.creation argsEq).mpr rfl)
  have installed := congrArg Subtype.val sameObject
  rw [Immutable.returned g.binding.keeps.sound g.binding.factory.object,
    Immutable.returned h.binding.keeps.sound h.binding.factory.object] at installed
  have samePost : w = post := Subtype.ext (pair_args (T.node.inj installed).2).1
  subst w
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,Subtype.ext (g.binding.finish.trans h.binding.finish.symm)⟩

theorem Entry.observed (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) {s : T} {x : Objects.Value}
    (run : Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args readThis)
      out)) (reply : out.val = normalOut s (.val x)) :
    s = ready.val ∧ T.val x = recvArg.val := by
  have eq := reply.symm.trans ((h.read_iff values).mp run)
  have parts := pair_args (T.node.inj eq).2
  have selected : T.val x = Concrete.asVal recvArg.val := congrArg (fun y => y.atN 1) parts.2
  exact ⟨parts.1,selected.trans (Value_asVal h.input.receiver)⟩

theorem Entry.no_stale (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) {x : Objects.Value}
    (reply : out.val = normalOut st.val (.val x)) :
    ¬Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args readThis)
      out) := by
  intro run
  exact h.changed (Subtype.ext (h.observed values run reply).1.symm)

theorem Entry.no_object (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) (primitive : Primitive recvArg.val)
    {s : T} (reply : out.val = normalOut s (loc i)) :
    ¬Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args readThis)
      out) := by
  intro run
  have same := (h.observed values run reply).2
  rw [← same] at primitive
  cases primitive

def omittedReceiver : E .t_value := F.value_prim_1 F.undef_0

theorem omitted (cfg : Input) :
    ∃ (st : St) (n : Nat) (ready : St),
      Binding.Placed F.state_initial_0 Binding.root [.reset true] (Binding.origin Param.example) n st ∧
      ready ≠ st ∧
      ∃ (args : E (.seq .t_value)), args.val = Formal.argv [] ∧
        ∃ out, Execution.Derives cfg (.expr st Binding.caller
          (F.spec_entering_func_code_4 (WithStmt.pointer n) omittedReceiver args readThis) out) ∧
          out.val = normalOut ready.val undef ∧
          ∀ (other : E .t_out), Execution.Derives cfg (.expr st Binding.caller
            (F.spec_entering_func_code_4 (WithStmt.pointer n) omittedReceiver args readThis) other) →
            ∀ t i, other.val ≠ normalOut t (loc i) := by
  have undefEq : omittedReceiver.val = undef := WithStmt.undef_value
  have primitive : Primitive omittedReceiver.val := by rw [undefEq]; exact .undef
  have inputs : Formal.Values F.state_initial_0.val [] := by intro _ h; cases h
  obtain ⟨n,st,_,_,_,_,_,ready,_,obj,entry,_,read⟩ :=
    initial cfg Param.parsed (.primitive primitive) inputs (by decide)
  refine ⟨st,n,ready,obj,entry.changed,inputs.terms,rfl,_,read,?_,?_⟩
  · rw [← undefEq]
    exact (entry.read_iff rfl).mp read
  · intro other run t i reply
    exact entry.no_object rfl primitive reply run

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.Entry.unique
#print axioms JsProof.JSCert.Source.Entering.Entry.observed
#print axioms JsProof.JSCert.Source.Entering.Entry.no_stale
#print axioms JsProof.JSCert.Source.Entering.Entry.no_object
#print axioms JsProof.JSCert.Source.Entering.omitted
