import FlowGlobalVisibilityRun
import FlowTryDeleteBinding
import Test262GlobalPrimitive

/-!
Assignment and declaration for the standard non-writable globals.
Set returns a Boolean before strictness is applied. A failed sloppy
write still yields its right-hand side to the enclosing assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
abbrev Script := GlobalPrimitive.Program
abbrev Reserved := GlobalPrimitive.Name
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

def create (slot : Variable) (cfg := false) : Code Store Unit :=
  .read fun h => fetch (h.node 0) fun o =>
    require (o.own slot.key = none ∧ o.extensible = true)
      (define slot.key (.data .undef true true cfg))

theorem created (x : Reserved) (y : Variable) (cfg : Bool) :
    store (create y cfg) (root x) = some (declare x y cfg) := by
  change store (require ((GlobalPrimitive.locked x).own y.key = none ∧
    (GlobalPrimitive.locked x).extensible = true) _) _ = _
  rw [require,ite_eq_left ⟨GlobalPrimitive.declare_fresh x y,rfl⟩];rfl

def assign (call : Hook) (x : Reserved) (i : ObjectId) (strict : Bool) (v : V) :
    Code Store (Objects.Completion V) :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i x.key v (.object i) 1).bind fun status =>
    .read fun h => .done (GlobalPrimitive.finish strict v (status,h)).1

theorem set_iff {out : Objects.Completion Bool} :
    Trace (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i x.key v (.object i) 1) h out t ↔
      Objects.Set call h i x.key v (.object i) 1 (out,t) :=
  Flow.VM.execution_iff.trans ((Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models call) ..).trans Objects.set_iff.symm)

theorem finish_keeps (status : Objects.Completion Bool) :
    ((GlobalPrimitive.finish strict v (status,h)).1,h) =
      GlobalPrimitive.finish strict v (status,h) := by
  cases strict <;> cases status with
  | normal b => cases b <;> rfl
  | _ => rfl

theorem assign_iff {out : Objects.Completion V} :
    Trace (assign call x i strict v) h out t ↔ Assign x h i strict v call (out,t) := by
  rw [assign,bind_iff]
  constructor
  · rintro ⟨status,q,ran,last⟩
    rw [Trace,trace_iff,effect,effect,Option.some.injEq] at last
    refine ⟨_,set_iff.mp ran,?_⟩
    exact finish_keeps status |>.symm.trans last
  · rintro ⟨⟨status,q⟩,ran,last⟩
    refine ⟨_,_,set_iff.mpr ran,?_⟩
    rw [Trace,trace_iff,effect,effect,Option.some.injEq]
    exact (finish_keeps status).trans last

theorem rejected (locked : Fixed x h i) (strict : Bool) (v : V) (call : Hook) :
    effect (assign call x i strict v) h =
      some ((if strict then .typeError else .normal v),h) :=
  trace_iff.mp (assign_iff.mpr (locked.assign_iff.mpr rfl))

theorem committed {slot : Variable} (saved : Committed x slot v h t) (call : Hook) :
    store (put call 0 slot.key v 1) h = some t ∧
    effect (read call 0 slot.key 1) t = some (v,t) :=
  ⟨store_trace.mp (put_iff.mpr (saved.2 call).1),trace_iff.mp (read_iff.mpr (saved.2 call).2)⟩

theorem load (locked : Fixed x h i) (call : Hook) :
    effect (read call i x.key 1) h = some (.primitive x.value,h) :=
  trace_iff.mp (read_iff.mpr (locked.load call))

theorem guard_ok {a : Prop} [Decidable a] {k : Code Store Unit} :
    store (require a k) h = some t ↔ a ∧ store k h = some t := by
  rw [←store_trace,←store_trace,Flow.VM.execution_iff,Flow.VM.execution_iff,require_iff]

theorem finish_ok {a : Prop} [Decidable a] :
    store (require a (.done ())) h = some t ↔ a ∧ t = h := by
  rw [guard_ok]
  exact and_congr_right fun _ => (Option.some.injEq h t).to_iff.trans eq_comm

end JsProof.Test262.GlobalPrimitiveComposition
