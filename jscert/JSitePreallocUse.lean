import JSitePreallocChecked

/-!
Omitted properties and explicit undefined have the same derivations.
The receiver may vary. A self-referential continuation cannot arise
from either call, even when the prototype is the initial global object.
-/
namespace JsProof.JSCert.Typed.Invariant.Preallocated
open Concrete Total Total.Heap Values Window Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {p q receiver : E .t_value} {args : E (.seq .t_value)}
  {cfg : Input} {s : State} {ctx : Typed.Context} {out : E .t_out}
  {code : E .t_ext_expr} {a b : T}
variable {n : Nat} {parent : Option Nat}
  {receiver' : E .t_value} {args' : E (.seq .t_value)}

theorem omitted (hs : StateOK s.val) (hc : Context s.val ctx.val)
    (thisValue : Value s.val receiver.val) (val : p.val = Prototype.edge parent)
    (value : Value s.val p.val) :
    Ready s ctx receiver (F.sym47 p F.nil_0) parent := by
  refine ⟨hs,hc,thisValue,?_,?_,?_,?_⟩ <;> rw [one_eq value.clean]
  · rfl
  · intro x mem
    obtain rfl : x = p.val := List.mem_singleton.mp mem
    exact value
  · exact val
  · rfl

theorem explicit_undefined (hs : StateOK s.val) (hc : Context s.val ctx.val)
    (thisValue : Value s.val receiver.val) (val : p.val = Prototype.edge parent)
    (value : Value s.val p.val) :
    Ready s ctx receiver (two p F.undef_0) parent := by
  have pad : (F.value_prim_1 F.undef_0).val.ok = true :=
    (congrArg T.ok Prototype.undefined_box).trans (by simp [Concrete.undef,T.ok])
  refine ⟨hs,hc,thisValue,?_,?_,?_,?_⟩ <;> rw [two_eq value.clean pad,Prototype.undefined_box]
  · rfl
  · intro x mem
    change x ∈ [p.val,undef] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact value
    · rw [List.mem_singleton.mp tail]
      exact .primitive .undef
  · exact val
  · rfl

theorem same_call (a : Ready s ctx receiver args parent)
    (b : Ready s ctx receiver' args' parent) :
    Execution.Derives cfg (.expr s ctx (createCall receiver args) out) ↔
    Execution.Derives cfg (.expr s ctx (createCall receiver' args') out) := by
  obtain ⟨n,alloc⟩ := a.state.allocation
  exact (a.iff alloc).trans (b.iff alloc).symm

theorem same_omission (hs : StateOK s.val) (hc : Context s.val ctx.val)
    (left : Value s.val receiver.val) (right : Value s.val receiver'.val)
    (val : p.val = Prototype.edge parent) (value : Value s.val p.val) :
    Execution.Derives cfg (.expr s ctx (createCall receiver (F.sym47 p F.nil_0)) out) ↔
    Execution.Derives cfg (.expr s ctx (createCall receiver' (two p F.undef_0)) out) :=
  same_call (omitted hs hc left val value) (explicit_undefined hs hc right val value)

def withGlobal :=
  createCall F.undef_0 (F.sym47 (F.value_object_1 PropertyRead.global) F.nil_0)

theorem global_entry :
    Ready PropertyRead.base PropertyRead.cx (F.value_prim_1 F.undef_0)
      (F.sym47 (F.value_object_1 PropertyRead.global) F.nil_0) (some 21) := by
  have context : Context PropertyRead.base.val PropertyRead.cx.val :=
    initial_typed_context (v:=false) (compute_eq (k:="false") (xs:=[]) r286 rfl rfl)
  have thisValue : Value PropertyRead.base.val (F.value_prim_1 F.undef_0).val := by
    rw [Prototype.undefined_box]; exact .primitive .undef
  apply omitted initial_typed_state context thisValue PropertyRead.receiver_eq
  change Value PropertyRead.base.val PropertyRead.receiver.val
  rw [PropertyRead.receiver_eq]
  exact .object (initial_typed_state.builtin (by decide))

theorem global_call (table : NoSymbols.Tables cfg) :
    let start := PropertyRead.base
    let cx := PropertyRead.cx
    (∃ out, Execution.Derives cfg (.expr start cx withGlobal out)) ∧
    ∀ out, Execution.Derives cfg (.expr start cx withGlobal out) →
      Prototype.Created cfg start cx 1 (some 21) withGlobal out ∧
      out.val = normalOut (Prototype.inserted start.val 1 (some 21)) (loc 65537) ∧
      ES5Tables (out.val.atN 0) := by
  have alloc : Allocation PropertyRead.base.val 1 := state_projection.symm ▸ allocation_start
  refine ⟨global_entry.produces alloc cfg,?_⟩
  intro result run
  have verified := global_entry.checked alloc table run
  exact ⟨verified,verified.exact,verified.heap.tables initial_tables⟩

end JsProof.JSCert.Typed.Invariant.Preallocated
