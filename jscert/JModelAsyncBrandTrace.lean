import JModelAsyncBrandOrders

/-!
Replay the same FIFO machine with no assertion about its final data.
This includes both rejected comparisons. The first failure suppresses
the later private access and the two rejected capabilities are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.BrandCall
open Test262 AsyncRelationBrand
open AsyncPrivateCall (Task)

variable {W : Type} {w : W} {p : AsyncRelationBrand.Program}
  {s t : AsyncRelationBrand.World} {js : List (Async.Job Task)}

def Trace (w : W) (p : AsyncRelationBrand.Program) (s : AsyncRelationBrand.World)
    (js : List (Async.Job Task)) (t : AsyncRelationBrand.World) :=
  ∀ seed, AsyncBatch.Path w (processor p) (launchPlan p) (fun _ => true) seed s js t

theorem trace_iff : Trace w p s js t ↔
    launch p = some s ∧ Reactions.Runs (engine p) s js t := by
  rw [Trace,AsyncBatch.overwrite (launch_eq p),and_iff_left rfl]
  rfl

def Seen (w : W) (p : AsyncRelationBrand.Program) (budget : Nat)
    (checks : List Bool) (reports : List Async.Outcome) (unhandled : List Nat) :=
  ∃ s js t, Trace w p s js t ∧ js.length ≤ budget ∧ t.data.checks = checks ∧
    t.data.reports = reports ∧ t.tasks.unhandled = unhandled

theorem seen_iff {n : Nat} {xs : List Bool} {rs : List Async.Outcome} {us : List Nat} :
    Seen w p n xs rs us ↔ AsyncRelationBrand.observe p n = some (xs,rs,us) := by
  constructor
  · rintro ⟨u,history,v,trace,len,rfl,rfl,rfl⟩
    obtain ⟨init,jobs⟩ := trace_iff.mp trace
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le len
    exact Objects.Assign.bind_some_iff.mpr ⟨_,init,Objects.Assign.bind_some_iff.mpr
      ⟨_,jobs.replay extra,rfl⟩⟩
  · intro ok
    obtain ⟨u,init,ok⟩ := AsyncEdge.bind_some ok
    obtain ⟨v,run,eq⟩ := AsyncEdge.bind_some ok
    obtain ⟨history,jobs,len⟩ := Reactions.Engine.sound run
    cases eq
    exact ⟨u,history,v,trace_iff.mpr ⟨init,jobs⟩,len,rfl,rfl,rfl⟩

theorem failed_first (w : W) (a b y : Bool) :
    Seen w ⟨a,b,!a,y⟩ 4 [a] [.rejected (.testError 2)] [] :=
  seen_iff.mpr (AsyncRelationBrand.failed_first a b y)

theorem failed_second (w : W) (a b : Bool) :
    Seen w ⟨a,b,a,!b⟩ 7 [a,b] [.rejected (.testError 3)] [] :=
  seen_iff.mpr (AsyncRelationBrand.failed_second a b)

end JsProof.JSCert.Registered.BrandCall
