import JSourceNestedEntry

/-!
The callee is created before its argument is evaluated. Nested calls load
closures in the reverse of the dataflow order, then invoke those exact
addresses from the innermost to the outermost call.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {fns more : List Pipe.Ref} {s : T}

theorem resident_append (a : Pipe.Resident s fns ps) (b : Pipe.Resident s more qs) :
    Pipe.Resident s (fns ++ more) (ps ++ qs) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

theorem resident_reverse (h : Pipe.Resident s fns ps) :
    Pipe.Resident s fns.reverse ps.reverse := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact resident_append ih (.cons head .nil)

def Schedule (cfg : Input) (st : St) (cx : Ctx) (ps : List Package)
    (x : Flow.Val) (after : St) (y : Flow.Val) :=
  ∃ fns mid, Pipe.Creates cfg cx st ps.reverse fns mid ∧
    Pipe.Calls cfg cx Invoke.receiver mid fns.reverse x after y

structure Ordered (cfg : Input) (st : St) (n : Nat) (ps : List Package)
    (x : Flow.Val) (mid post : St) : Prop where
  loaded : Pipe.Loaded cfg st n ps.reverse mid
  calls : Pipe.ExecutionTrace cfg mid (n + 2 * ps.length) (Pipe.locations n ps.length).reverse
    Invoke.receiver ps x post

theorem order (cfg : Input) (h : Entry st cx n x) (ps : List Package) :
    ∃ mid post, Ordered cfg st n ps x mid post := by
  obtain ⟨mid,loaded⟩ := Pipe.load cfg h.basis h.counter ps.reverse
  have live := resident_reverse loaded.resident
  rw [List.reverse_reverse,List.length_reverse] at live
  have active : Pipe.Active mid Invoke.receiver x :=
    ⟨loaded.valid,Invoke.undefinedAt _,h.argument.later loaded.growth⟩
  have alloc := loaded.final
  rw [List.length_reverse] at alloc
  obtain ⟨post,calls⟩ := Pipe.execute cfg live active alloc
  exact ⟨mid,post,loaded,calls⟩

theorem Ordered.iff (h : Ordered cfg st n ps x mid after) (cx : Ctx) (other : St) (y : Flow.Val) :
    Schedule cfg st cx ps x other y ↔ other = after ∧ y = Pipe.apply ps x := by
  constructor
  · rintro ⟨fns,t,created,invoked⟩
    obtain ⟨rfl,rfl⟩ := (h.loaded.exact _ _ _).mp created
    rw [List.length_reverse] at invoked
    exact (h.calls.exact _ _ _).mp invoked
  · rintro ⟨rfl,rfl⟩
    have created := h.loaded.creates cx
    rw [List.length_reverse] at created
    exact ⟨_,_,created,h.calls.ran cx⟩

theorem Ordered.prior (h : Ordered cfg st n ps x mid after) : Pipeline.Prior st.val after.val := by
  refine ⟨h.loaded.objects.trans h.calls.objects,?_⟩
  intro key live
  rw [h.calls.environments _ (h.loaded.growth.environment _ live),h.loaded.environments]

theorem Ordered.counter (h : Ordered cfg st n ps x mid after) :
    Allocation after.val (n + 5 * ps.length) := by
  rw [show n + 5 * ps.length = n + 2 * ps.length + 3 * ps.length by omega]
  exact h.calls.final

theorem Ordered.closures (h : Ordered cfg st n ps x mid after) :
    (Pipe.locations n ps.length).reverse.Nodup ∧
      Pipe.Resident after.val (Pipe.locations n ps.length).reverse ps := by
  have live := resident_reverse (h.loaded.resident.preserve h.calls.objects)
  rw [List.reverse_reverse,List.length_reverse] at live
  exact ⟨(List.reverse_perm _).nodup_iff.mpr (Pipe.distinct_locations _ _),live⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.resident_append
#print axioms JsProof.JSCert.Source.Nested.resident_reverse
#print axioms JsProof.JSCert.Source.Nested.order
#print axioms JsProof.JSCert.Source.Nested.Ordered.iff
#print axioms JsProof.JSCert.Source.Nested.Ordered.prior
#print axioms JsProof.JSCert.Source.Nested.Ordered.counter
#print axioms JsProof.JSCert.Source.Nested.Ordered.closures
