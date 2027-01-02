import JSourceInvokeEval

/-! An argument that changes the heap. Evaluate a list of identical
empty-object expressions from left to right. Their values are distinct
addresses in increasing order. This makes a reversal observable. -/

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

def fresh (n : Nat) : Flow.Val := .object (n + 65536)
def addresses (n count : Nat) : List Flow.Val := (List.range' n count).map fresh
def literals (count : Nat) := List.replicate count WithStmt.literal

theorem addresses_unique (n count : Nat) : (addresses n count).Nodup := by
  refine (List.nodup_range' 1).map fresh ?_
  intro i j ne eq
  apply ne
  exact Nat.add_right_cancel (Objects.Value.object.inj eq)

theorem addresses_at {count i : Nat} (n : Nat) (within : i < count) :
    (addresses n count)[i]? = some (fresh (n + i)) := by
  induction count generalizing n i with
  | zero => omega
  | succ k ih =>
    change (fresh n :: addresses (n+1) k)[i]? = _
    cases i with
    | zero => rfl
    | succ i =>
      have same : n + (i + 1) = n + 1 + i := by omega
      rw [same]
      exact ih (n+1) (i := i) (by omega)

theorem literal (h : WithStmt.Prepared st.val n)
    (context : Typed.Invariant.Context st.val cx.val) :
    Evaluation cfg st cx WithStmt.literal.val h.store (.val (fresh n)) := by
  refine ⟨h.state,context,WithStmt.literal_source,WithStmt.literal.property,
    h.final,h.later,h.value,⟨⟨_,_,?_,?_,h.fetch⟩,?_⟩⟩
  · exact node_eq r724 (single_ok WithStmt.literal_source.clean)
  · rw [ret_value h.final (callee_value h.live),boxed_value]
    rfl
  · exact fun run code => h.fetch_only (execution_projects cfg) context run code

structure Batch (st : St) (n count : Nat) (post : St) : Prop where
  initial : Allocation st.val n
  next : Allocation post.val (n+count)
  old : ∀ x, Bound (st.val.atN 0) x → getObj post.val x = getObj st.val x
  objects : ∀ i, i < count → getObj post.val (ArgObject.addr (n+i)) = WithStmt.shape
  environments : post.val.atN 1 = st.val.atN 1

theorem allocate (state : StateOK st.val) (counter : Allocation st.val n)
    (context : Typed.Invariant.Context st.val cx.val) (cfg : Input) (count : Nat) :
    ∃ post, Ordered cfg cx st (literals count) post (addresses n count) ∧
      Batch st n count post := by
  induction count generalizing st n with
  | zero => exact ⟨st,.nil state,counter,counter,fun _ _ => rfl,fun _ bad => by omega,rfl⟩
  | succ k ih =>
    let one : WithStmt.Prepared st.val n := ⟨state,counter⟩
    have ext := counter.object_alloc WithStmt.shape
    obtain ⟨post,tail,batch⟩ := ih (st := one.store) one.final ext.2.1 (context.later one.later)
    have adjust : n + (k + 1) = n + 1 + k := by omega
    have termsEq : literals (k+1) = WithStmt.literal :: literals k := List.replicate_succ
    refine ⟨post,?_,counter,adjust.symm ▸ batch.next,?_,?_,
      batch.environments.trans ext.2.2.2.2⟩
    · rw [termsEq]
      exact .cons (literal one context) tail
    · intro key member
      have live := (state.domain _).mpr member
      have other : key ≠ ArgObject.addr n := fun eq => counter.future_object
        (Nat.le_refl _) (by rw [eq] at member; exact member)
      have step : getObj one.store.val key = getObj st.val key := ext.2.2.2.1 key other
      exact (batch.old key ((one.final.domain _).mp (step.symm ▸ live))).trans step
    · intro i within
      cases i with
      | zero => exact (batch.old _ ((one.final.domain _).mp one.live)).trans one.read
      | succ i =>
        rw [show n + (i+1) = n+1+i from by omega]
        exact batch.objects i (by omega)

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.addresses_unique
#print axioms JsProof.JSCert.Source.Invoke.addresses_at
#print axioms JsProof.JSCert.Source.Invoke.literal
#print axioms JsProof.JSCert.Source.Invoke.allocate
