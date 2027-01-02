import JSourcePipeExecute

/-!
A launch performs the actual function constructions and then runs every
call. Its input is the argument of the first function. With no functions
both the heap and the argument are preserved.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}
  {x y z : Flow.Val} {after : St} {more : List Ref}

def Launch (cfg : Input) (caller : Ctx) (recv : E .t_value) (st : St)
    (ps : List Package) (x : Flow.Val) (after : St) (y : Flow.Val) :=
  ∃ fns mid, Creates cfg caller st ps fns mid ∧ Calls cfg caller recv mid fns x after y

structure Session (cfg : Input) (st : St) (n : Nat) (ps : List Package)
    (recv : E .t_value) (x : Flow.Val) (mid after : St) : Prop where
  input : Active st recv x
  loaded : Loaded cfg st n ps mid
  execution : ExecutionTrace cfg mid (n + 2 * ps.length) (locations n ps.length) recv ps x after

theorem launch (cfg : Input) (active : Active st recv x)
    (counter : Allocation st.val n) (ps : List Package) :
    ∃ mid after, Session cfg st n ps recv x mid after := by
  obtain ⟨mid,loaded⟩ := load cfg active.basis counter ps
  have live : Active mid recv x :=
    ⟨loaded.valid,active.receiver.later loaded.growth,active.value.later loaded.growth⟩
  obtain ⟨after,trace⟩ := execute cfg loaded.resident live loaded.final
  exact ⟨mid,after,active,loaded,trace⟩

theorem Session.iff (h : Session cfg st n ps recv x mid after)
    (caller : Ctx) (t : St) (y : Flow.Val) :
    Launch cfg caller recv st ps x t y ↔ t = after ∧ y = apply ps x := by
  constructor
  · rintro ⟨fns,start,created,sequence⟩
    obtain ⟨rfl,rfl⟩ := (h.loaded.exact _ _ _).mp created
    exact (h.execution.exact _ _ _).mp sequence
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,h.loaded.creates caller,h.execution.ran caller⟩

theorem Session.counter (h : Session cfg st n ps recv x mid after) :
    Allocation after.val (n + 5 * ps.length) := by
  rw [show n + 5 * ps.length = n + 2 * ps.length + 3 * ps.length by omega]
  exact h.execution.final

theorem Session.preserved (h : Session cfg st n ps recv x mid after) :
    Preserved st.val after.val ∧
      ∀ k, Bound (st.val.atN 1) k → getKey (after.val.atN 1) k = getKey (st.val.atN 1) k := by
  refine ⟨h.loaded.objects.trans h.execution.objects,fun k live => ?_⟩
  rw [h.execution.environments k (h.loaded.growth.environment _ live),h.loaded.environments]

theorem Session.closures (h : Session cfg st n ps recv x mid after) :
    (locations n ps.length).Nodup ∧ Resident after.val (locations n ps.length) ps :=
  ⟨distinct_locations _ _,h.loaded.resident.preserve h.execution.objects⟩

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.launch
#print axioms JsProof.JSCert.Source.Pipe.Session.iff
#print axioms JsProof.JSCert.Source.Pipe.Session.counter
#print axioms JsProof.JSCert.Source.Pipe.Session.preserved
#print axioms JsProof.JSCert.Source.Pipe.Session.closures
