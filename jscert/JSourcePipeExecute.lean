import JSourcePipeRun

/-! An arbitrary resident sequence runs deterministically without changing
the old objects or the caller's environment records. The result remains
a valid input and the same closures can be called again.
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

structure ExecutionTrace (cfg : Input) (st : St) (n : Nat) (fns : List Ref)
    (recv : E .t_value) (ps : List Package) (x : Flow.Val) (after : St) : Prop where
  initial : Allocation st.val n
  final : Allocation after.val (n + 3 * ps.length)
  output : Active after recv (apply ps x)
  growth : Later st.val after.val
  objects : Preserved st.val after.val
  environments : ∀ k, Bound (st.val.atN 1) k → getKey (after.val.atN 1) k = getKey (st.val.atN 1) k
  exact : ∀ caller t z, Calls cfg caller recv st fns x t z ↔ t = after ∧ z = apply ps x

theorem execute (cfg : Input) (loaded : Resident st.val fns ps)
    (active : Active st recv x) (counter : Allocation st.val n) :
    ∃ after, ExecutionTrace cfg st n fns recv ps x after := by
  induction ps generalizing st n x fns with
  | nil =>
    cases loaded
    refine ⟨st,counter,counter,active,.refl _,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro caller t z
    constructor
    · intro trace
      cases trace
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .nil _ _
  | cons p ps ih =>
    cases loaded with
    | @cons fn fns _ _ head rest =>
      obtain ⟨mid,called⟩ := DefaultCall.start (active.enter head) cfg
      have frame := called.footprint counter
      have preserved : Preserved st.val mid.val :=
        fun k here => frame.read ((active.basis.state.domain k).mp here)
      obtain ⟨after,tail⟩ := ih (rest.preserve preserved) (active.next (p := p) called) frame.final
      refine ⟨after,counter,?_,tail.output,frame.later.trans tail.growth,
        preserved.trans tail.objects,?_,?_⟩
      · rw [List.length_cons,show n + 3 * (ps.length + 1) = n + 3 + 3 * ps.length by omega]
        exact tail.final
      · intro k live
        exact (tail.environments k (frame.later.environment k live)).trans (frame.environment live)
      · intro caller t z
        exact (Calls.cons_iff (p := p) called).trans (tail.exact caller t z)

theorem ExecutionTrace.ran
    (h : ExecutionTrace cfg st n fns recv ps x after) (caller : Ctx) :
    Calls cfg caller recv st fns x after (apply ps x) :=
  (h.exact _ _ _).mpr ⟨rfl,rfl⟩

theorem ExecutionTrace.repeat
    (h : ExecutionTrace cfg st n fns recv ps x after) (loaded : Resident st.val fns ps) :
    ∃ next, ExecutionTrace cfg after (n + 3 * ps.length) fns recv ps (apply ps x) next :=
  execute cfg (loaded.preserve h.objects) h.output h.final

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.execute
#print axioms JsProof.JSCert.Source.Pipe.ExecutionTrace.ran
#print axioms JsProof.JSCert.Source.Pipe.ExecutionTrace.repeat
