import JSiteProtoCreate

/-!
Record the fresh address, the exact new heap, and the end of the old
prototype chain on every successful construction. For this continuation
only a null prototype or an already live object is admissible.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}
variable {n : Nat} {code : E .t_ext_expr} {out : E .t_out}

theorem request_input (h : WithStmt.Prepared s.val n)
    (context : Context s.val ctx.val) (val : p.val = edge parent) (value : Value s.val p.val) :
    InputOK (.expr s ctx (request p) out) := by
  apply entered h.state context
  rw [request_eq val]
  exact .node (.group19 .spec_call_object_create_1_2) r605
    (.args (.answer (.value value)) (.args (.answer (.value (.primitive .undef))) .noArgs))

theorem completed (h : WithStmt.Prepared s.val n) (allowed : Available s.val parent)
    (eq : out.val = result s n parent) :
    OutputOK (.expr s ctx code out) ∧
    Post s.val n parent (out.val.atN 0) ∧ Advances s.val out.val := by
  have made := post h allowed
  have value : Value (inserted s.val n parent) (address n) :=
    .object (made.own.symm ▸ (fresh h.state allowed).live)
  change (out.val.ok = true ∧ Outcome out.val) ∧ _
  rw [eq]
  exact ⟨⟨normal_ok made.state value,.terminated made.state (.normal (.value value))⟩,
    made,.inr (made.frame.later h.state)⟩

structure Created (cfg : Input) (s : State) (ctx : Typed.Context)
    (n : Nat) (parent : Option Nat) (command : E .t_ext_expr) (out : E .t_out) : Prop where
  entry : InputOK (.expr s ctx command out)
  certified : Inspection.Certified cfg (.expr s ctx command out)
  output : OutputOK (.expr s ctx command out)
  exact : out.val = result s n parent
  heap : Post s.val n parent (out.val.atN 0)
  advances : Advances s.val out.val

theorem every (table : NoSymbols.Tables cfg)
    (h : WithStmt.Prepared s.val n) (context : Context s.val ctx.val)
    (val : p.val = edge parent) (value : Value s.val p.val)
    (d : Execution.Derives cfg (.expr s ctx (request p) out)) :
    Created cfg s ctx n parent (request p) out := by
  have input := request_input (out:=out) h context val value
  have eq := (create_iff h val).mp d
  obtain ⟨valid,heap,later⟩ := completed (ctx:=ctx) (code:=request p) h (available (val ▸ value)) eq
  exact ⟨input,(NoSymbols.execution_iff table (NoSymbols.ofInput input)).mp d,
    valid,eq,heap,later⟩

theorem creation (table : NoSymbols.Tables cfg)
    (state : StateOK s.val) (context : Context s.val ctx.val)
    (val : p.val = edge parent) (value : Value s.val p.val) :
    ∃ n, Allocation s.val n ∧
      (∃ out, Execution.Derives cfg (.expr s ctx (request p) out)) ∧
      ∀ out, Execution.Derives cfg (.expr s ctx (request p) out) →
        Created cfg s ctx n parent (request p) out := by
  obtain ⟨n,alloc⟩ := state.allocation
  have h : WithStmt.Prepared s.val n := ⟨state,alloc⟩
  exact ⟨n,alloc,⟨_,construct h val⟩,fun _ => every table h context val value⟩

end JsProof.JSCert.Typed.Invariant.Prototype
