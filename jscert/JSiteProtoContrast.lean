import JSiteProtoSafe

/-!
Contrast an arbitrary continuation with the one produced by running
Object.create. For the same pre-state and the same requested prototype,
the first can produce a cycle while the second necessarily returns a
separate, newly allocated object with a terminating prototype chain.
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

theorem guard_iff (p : E .t_value) :
    Execution.Guard.prototype p.val = some true ↔ ∃ parent, p.val = edge parent := by
  rw [Execution.Guard.prototype_iff]
  constructor
  · rintro (eq | ⟨i,eq⟩)
    · exact ⟨none,eq⟩
    · exact ⟨some i,eq⟩
  · rintro ⟨_ | i,eq⟩
    · exact .inl eq
    · exact .inr ⟨i,eq⟩

theorem all_cyclic (r : HeapReplay.Ready s l o c m) (addr : l.val = loc i)
    (d : Execution.Derives cfg (.expr s ctx (continuation s l (F.value_object_1 l)) out)) :
    ¬ OutputOK (.expr s ctx (continuation s l (F.value_object_1 l)) out) := by
  have val : (F.value_object_1 l).val = edge (some i) := emitted addr
  have eq := continuation_only r addr val d (continuation_eq r addr val)
  intro valid
  have done : Outcome out.val := valid.2
  rw [eq] at done
  exact self_cycle r addr (terminal_state done rfl)

theorem contrast (r : HeapReplay.Ready s l o c m)
    (table : NoSymbols.Tables cfg) (state : StateOK s.val) (tables : ES5Tables s.val)
    (context : Context s.val ctx.val) (addr : l.val = loc i) :
    let proto := F.value_object_1 l
    Collision cfg s ctx r ∧
      (∀ out, Execution.Derives cfg (.expr s ctx (continuation s l proto) out) →
        ¬ OutputOK (.expr s ctx (continuation s l proto) out)) ∧
      ∃ n, Allocation s.val n ∧
        (∃ out, Execution.Derives cfg (.expr s ctx (request proto) out)) ∧
        ∀ out, Execution.Derives cfg (.expr s ctx (request proto) out) →
          Created cfg s ctx n (some i) (request proto) out ∧
          ES5Tables (out.val.atN 0) ∧ l.val ≠ address n := by
  intro proto
  have val : proto.val = edge (some i) := emitted addr
  have value : Value s.val proto.val := (emitted addr).symm ▸ live r state addr
  obtain ⟨next,a,existsRun,all⟩ := creation table state context val value
  refine ⟨collision r table state tables context addr,fun _ => all_cyclic r addr,
    next,a,existsRun,?_⟩
  intro result run
  have ok := all result run
  exact ⟨ok,ok.heap.tables tables,fun same => ok.heap.different (addr.symm.trans same)⟩

theorem null_value : (F.value_prim_1 F.null_0).val = edge none := by
  change op {} "value_prim" [op {} "null" []] = nullV
  rw [compute_eq (v:=nullV) (xs:=[]) r322 rfl rfl]
  exact compute_eq r1016 (by simp [nullV,T.ok]) rfl

theorem starts_null (table : NoSymbols.Tables cfg)
    (state : StateOK s.val) (context : Context s.val ctx.val) :
    ∃ n, Allocation s.val n ∧
      (∃ out, Execution.Derives cfg (.expr s ctx (request F.null_0) out)) ∧
      ∀ out, Execution.Derives cfg (.expr s ctx (request F.null_0) out) →
        Created cfg s ctx n none (request F.null_0) out :=
  creation table state context null_value (by rw [null_value]; exact .primitive .null)

end JsProof.JSCert.Typed.Invariant.Prototype
