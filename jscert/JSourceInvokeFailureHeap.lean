import JSourceInvokeFailure

/-! The nested TypeError changes only one more object. All previously
allocated arguments, the function and prototype, and the original
environment table survive. No parameter frame was opened. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {k count : Nat} {b : Creation.Build st scope cmds source n}

def faultIndex (n k count : Nat) := n + 2 + allocatedCount k count
def faultHeap (post : St) (n k count : Nat) :=
  TypeErrorBox.outHeap post (faultIndex n k count)

theorem Failure.run (h : Failure cfg cx b k count post) (clean : (tree rest).ok = true) :
    ∃ out, Execution.Derives cfg (.expr st cx (immediate cmds source (failing k count rest)) out) ∧
      out.val = done (faultHeap post n k count)
        (result "throw" (ArgObject.addr (faultIndex n k count))) :=
  ⟨_,(h.iff clean).mpr (TypeErrorBox.abrupt h.state h.effects.next),
    TypeErrorBox.abrupt h.state h.effects.next⟩

theorem Failure.footprint (h : Failure cfg cx b k count post) :
    StateOK (faultHeap post n k count) ∧
    Allocation (faultHeap post n k count) (faultIndex n k count + 1) ∧
    getObj (faultHeap post n k count) (ArgObject.addr (faultIndex n k count)) = TypeErrorBox.raw ∧
    (faultHeap post n k count).atN 1 = st.val.atN 1 := by
  obtain ⟨state,read,_,env⟩ := TypeErrorBox.written h.state h.effects.next
  exact ⟨state,(h.effects.next.object_alloc TypeErrorBox.raw).2.1,read,
    env.trans (h.effects.environments.trans b.keeps.environments)⟩

theorem Failure.existing (h : Failure cfg cx b k count post)
    (live : IsObj (getObj b.result.val x)) :
    getObj (faultHeap post n k count) x = getObj b.result.val x := by
  have kept := h.effects.old x ((b.function.state.domain _).mp live)
  have other : x ≠ ArgObject.addr (faultIndex n k count) := by
    intro eq
    have bound := (h.state.domain x).mp (kept.symm ▸ live)
    rw [eq] at bound
    exact h.effects.next.future_object (Nat.le_refl _) bound
  exact ((TypeErrorBox.written h.state h.effects.next).2.2.1 x other).trans kept

theorem Failure.before (h : Failure cfg cx b k count post)
    (live : IsObj (getObj st.val x)) :
    getObj (faultHeap post n k count) x = getObj st.val x :=
  (h.existing ((b.unchanged live).symm ▸ live)).trans (b.unchanged live)

theorem Failure.objects (h : Failure cfg cx b k count post) (within : i < allocatedCount k count) :
    getObj (faultHeap post n k count) (ArgObject.addr (n+2+i)) = WithStmt.shape := by
  have other : ArgObject.addr (n+2+i) ≠ ArgObject.addr (faultIndex n k count) := by
    intro eq
    have clash : n+2+i+65536 = n+2+allocatedCount k count+65536 := loc_inj.mp eq
    omega
  exact ((TypeErrorBox.written h.state h.effects.next).2.2.1 _ other).trans (h.effects.objects i within)

theorem Failure.no_extra (h : Failure cfg cx b k count post) (future : faultIndex n k count < i) :
    ¬ Bound ((faultHeap post n k count).atN 0) (ArgObject.addr i) ∧
    ¬ Bound ((faultHeap post n k count).atN 1) (index i) :=
  ⟨h.footprint.2.1.future_object future,h.footprint.2.1.future_env future⟩

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Failure.run
#print axioms JsProof.JSCert.Source.Invoke.Failure.footprint
#print axioms JsProof.JSCert.Source.Invoke.Failure.existing
#print axioms JsProof.JSCert.Source.Invoke.Failure.before
#print axioms JsProof.JSCert.Source.Invoke.Failure.objects
#print axioms JsProof.JSCert.Source.Invoke.Failure.no_extra
