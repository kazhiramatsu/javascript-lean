import JModelAsyncBrandTrace

/-!
A successful class brand client traverses the full seven-stage chain.
The concrete trace identifies the initial and final heaps, pending
continuations, each reported check and every settled result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.BrandCall
open Test262 AsyncRelationBrand
open AsyncPrivateCall (Task undef)

variable {W : Type} {w : W} {p : AsyncRelationBrand.Program}
  {s t : AsyncRelationBrand.World} {js : List (Async.Job Task)}

theorem complete (h : Trace w p s js t) (history : stages js = sequence) :
    (∀ n, (∃ u, (engine p).run s n = some u) ↔ 7 ≤ n) ∧
    ∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  ⟨budget (trace_iff.mp h).2 history,fifo (trace_iff.mp h).2⟩

theorem all_settled {tasks : AsyncPrivateCall.Ledger} {n : Nat}
    (ok : ∀ id, id < n → ∃ x, tasks.lookup id = some (.settled (.fulfilled x))) :
    AsyncPrivateCall.resolved tasks n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,eq⟩ := ok n (Nat.lt_succ_self n)
    rw [AsyncPrivateCall.resolved,eq]
    exact ih (fun id bound => ok id (Nat.lt_succ_of_lt bound))

def Result (w : W) (p : AsyncRelationBrand.Program) :=
  ∃ s js t, Trace w p s js t ∧ stages js = sequence ∧
    t.data.checks = [p.firstExpected,p.secondExpected] ∧ t.data.reports = [undef] ∧
    t.tasks.fresh = 8 ∧ t.tasks.unhandled = [] ∧ t.tasks.queue = [] ∧
    ∀ id, id < t.tasks.fresh → ∃ x, t.tasks.lookup id = some (.settled (.fulfilled x))

theorem result_iff : Result w p ↔ Effects p := by
  constructor
  · rintro ⟨s,js,t,run,history,checks,report,count,handled,_,settled⟩
    obtain ⟨opened,steps⟩ := trace_iff.mp run
    refine ⟨s,js,t,opened,steps,history,checks,report,count,handled,?_⟩
    rw [← count]
    exact all_settled settled
  · rintro ⟨s,js,t,opened,steps,history,h⟩
    exact ⟨s,js,t,trace_iff.mpr ⟨opened,steps⟩,history,h.1,h.2.1,h.2.2.1,
      h.2.2.2.1,steps.empty,fulfilled h⟩

theorem answers : Result w p ↔ p.first = p.firstExpected ∧ p.second = p.secondExpected :=
  result_iff.trans (exact_answers p)

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    AsyncRelationBrand.Pass mode src ↔ Accepted sys w AsyncRelationBrand.lex
      AsyncRelationBrand.parse mode src (Result w) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => result_iff.symm

end JsProof.JSCert.Registered.BrandCall
