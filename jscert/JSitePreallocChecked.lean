import JSitePreallocCreate

/-!
A checked call at preallocated address 50. The first argument must be a
null value or an object of the entry heap. The second must be absent or
undefined. Extra arguments are allowed and do not affect the result.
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
variable {n : Nat} {parent : Option Nat} {xs : List T}

theorem actual_code {u : T} (values : ∀ x ∈ xs, Value u x) :
    Code u (.seq .t_value) (ls xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (.answer (.value (values x (.head _))))
      (ih (fun y mem => values y (.tail _ mem)))

theorem first_value {u : T} (values : ∀ x ∈ xs, Value u x) : Value u (xs.headD undef) := by
  cases xs with
  | nil => exact .primitive .undef
  | cons x xs => exact values x (.head _)

structure Ready (s : State) (ctx : Typed.Context) (receiver : E .t_value)
    (args : E (.seq .t_value)) (parent : Option Nat) : Prop where
  state : StateOK s.val
  context : Context s.val ctx.val
  thisValue : Value s.val receiver.val
  shape : args.val = ls args.val.args
  values : ∀ x ∈ args.val.args, Value s.val x
  first : args.val.args.headD undef = Prototype.edge parent
  second : args.val.args.tail.headD undef = undef

theorem Ready.live (r : Ready s ctx receiver args parent) : Value s.val (Prototype.edge parent) :=
  r.first ▸ first_value r.values

theorem Ready.actual (r : Ready s ctx receiver args parent) : Code s.val (.seq .t_value) args.val :=
  r.shape.symm ▸ actual_code r.values

theorem Ready.input (r : Ready s ctx receiver args parent) :
    InputOK (.expr s ctx (createCall receiver args) out) :=
  call_input r.state r.context r.thisValue r.actual

theorem Ready.iff (r : Ready s ctx receiver args parent) (alloc : Allocation s.val n) :
    Execution.Derives cfg (.expr s ctx (createCall receiver args) out) ↔
    out.val = Prototype.result s n parent :=
  create_call_iff (p:=⟨_,r.live.typed⟩) ⟨r.state,alloc⟩ rfl r.thisValue.clean
    (r.actual.clean r.state) r.first.symm r.second

theorem Ready.produces (r : Ready s ctx receiver args parent) (alloc : Allocation s.val n)
    (cfg : Input) : ∃ out, Execution.Derives cfg (.expr s ctx (createCall receiver args) out) :=
  let h : WithStmt.Prepared s.val n := ⟨r.state,alloc⟩
  let p : E .t_value := ⟨_,r.live.typed⟩
  ⟨_,(r.iff alloc).mpr (Prototype.updated_out h (p:=p) rfl)⟩

theorem Ready.checked (r : Ready s ctx receiver args parent) (alloc : Allocation s.val n)
    (table : NoSymbols.Tables cfg)
    (run : Execution.Derives cfg (.expr s ctx (createCall receiver args) out)) :
    Prototype.Created cfg s ctx n parent (createCall receiver args) out := by
  have eq := (r.iff alloc).mp run
  obtain ⟨ok,post,later⟩ := Prototype.completed (ctx:=ctx) (code:=createCall receiver args)
    ⟨r.state,alloc⟩ (Prototype.available r.live) eq
  exact ⟨r.input,(NoSymbols.execution_iff table (NoSymbols.ofInput r.input)).mp run,ok,eq,post,later⟩

theorem Ready.machine (r : Ready s ctx receiver args parent) (alloc : Allocation s.val n)
    (table : NoSymbols.Tables cfg) :
    Inspection.Steps cfg (fun _ => False) [.expr s ctx (createCall receiver args) out] [] ↔
      out.val = Prototype.result s n parent :=
  Inspection.closed_machine_iff.trans
    ((NoSymbols.execution_iff table (NoSymbols.ofInput r.input)).symm.trans (r.iff alloc))

end JsProof.JSCert.Typed.Invariant.Preallocated
