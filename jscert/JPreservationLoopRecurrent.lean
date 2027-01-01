import JPreservationLoopFinite

/-!
At a recurrent head a test succeeds, the body has a real derivation,
and the resulting state and saved value permit another iteration.
Progress rules out getting stuck or assuming an arbitrary subresult.
This excludes every finite answer in the inductive execution relation.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c l e p v t r out : T} {n : Nat} {I : T → T → Prop}

/-- A recurrent region of the state and completion-value space. -/
def Recurrent (cfg : Input) (c l e p : T) (I : T → T → Prop) :=
  ∀ {s v}, Ready s c l e p v → I s v →
    ∃ t r, Iteration cfg s c e p t r ∧ mode l r = .again ∧ I t (update v r)

theorem Recurrent.progress (again : Recurrent cfg c l e p I) : Progress cfg c l e p I := by
  intro s v ready inv
  obtain ⟨t,r,step,_,next⟩ := again ready inv
  exact .inr ⟨t,r,step,fun _ => next⟩

theorem Recurrent.no_schedule (again : Recurrent cfg c l e p I)
    (ready : Ready s c l e p v) (inv : I s v) :
    ¬Schedule cfg c l e p s v n t r := by
  intro schedule
  induction schedule with
  | halt test =>
    obtain ⟨_,_,step,_,_⟩ := again ready inv
    exact step.active_only test
  | finish expected exit | escape expected exit =>
    obtain ⟨_,_,step,repeatMode,_⟩ := again ready inv
    cases repeatMode.symm.trans ((step.same_mode expected l).trans exit)
  | more expected _ _ ih =>
    obtain ⟨_,_,step,_,next⟩ := again ready inv
    obtain ⟨rfl,rfl⟩ := expected.unique step
    exact ih (expected.next ready) next

theorem Recurrent.no_head (again : Recurrent cfg c l e p I)
    (ready : Ready s c l e p v) (inv : I s v) : ¬Runs cfg s c (head l e p v) out := by
  intro run
  obtain ⟨_,bound⟩ := within_iff.mp run
  obtain ⟨_,_,_,_,schedule,_⟩ := Progress.schedule_at again.progress ready inv bound
  exact again.no_schedule ready inv schedule

theorem Recurrent.no_run (again : Recurrent cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (inv : I s emptyRV) :
    ¬Runs cfg s c (loop l e p) out :=
  fun run => again.no_head ready inv ((start_iff ready).mp run)

theorem Recurrent.no_derivation {st : St} {cx : Ctx} {x : Ext}
    (again : Recurrent cfg cx.val l e p I) (o : Out)
    (ready : Ready st.val cx.val l e p emptyRV) (inv : I st.val emptyRV)
    (code : x.val = loop l e p) :
    ¬Execution.Derives cfg (.stat st cx x o) :=
  fun d => again.no_run ready inv (Runs.adjust d rfl rfl code rfl)

theorem Recurrent.no_effect (again : Recurrent cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (inv : I s emptyRV) :
    ¬Effect cfg s c (loop l e p) t r :=
  fun h => again.no_run ready inv h.witness

end JsProof.JSCert.Typed.Invariant.Loop
