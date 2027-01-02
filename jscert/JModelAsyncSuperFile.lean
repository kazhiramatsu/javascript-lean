import JModelAsyncSuperEnter
import JModelAsyncDrain

/-!
The returned text becomes the first queued argument. The assertion only
runs after the call and the result is forwarded to the report handler.
A mismatching expectation gives a handled failure after the same two jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SuperPrefix
open Test262 AsyncLiteralSuper
variable {W : Type} {w : W} {mode : Bool} {p : AsyncLiteralSuper.Program}

def Result (w : W) (mode : Bool) (p : AsyncLiteralSuper.Program) (yes : Bool) :=
  ∃ l f t u v, Calls w mode p l f t p.returned ∧ Entered p l f t ∧
    u.data = ({} : AsyncLiteralSuper.State) ∧
    u.tasks.lookup 0 = some (.pending [.report]) ∧
    u.tasks.queue = [(.resume,argument p.returned)] ∧
    AsyncDriver.Drains w (driver p.returned p.expected) u (history p.returned p.expected) v ∧
    v.data = final yes ∧ v.tasks.queue = [] ∧ v.tasks.unhandled = [] ∧
    v.tasks.lookup 0 = some (.settled (outcome yes)) ∧
    v.tasks.lookup 2 = some (.settled normal) ∧
    ∀ fuel, (driver p.returned p.expected).run fuel = some v ↔ 2 ≤ fuel

theorem result : Result w mode p (accepts p.returned p.expected) := by
  obtain ⟨l,f,t,run,entered⟩ := invoked mode p
  obtain ⟨u,v,r⟩ := AsyncLiteralSuper.complete p.returned p.expected
  have drain : AsyncDriver.Drains w (driver p.returned p.expected) u
      (history p.returned p.expected) v :=
    AsyncDriver.drains_iff.mpr ⟨r.launch,r.jobs,r.handled⟩
  exact ⟨l,f,t,u,v,calls_iff.mpr run,entered,r.notInline,r.pending,r.first,
    drain,r.posted,r.jobs.empty,r.handled,r.promise,r.result,drain.budget⟩

theorem effect_iff : Result w mode p true ↔ AsyncLiteralSuper.Effect mode p := by
  constructor
  · rintro ⟨l,f,t,u,v,call,_,_,_,_,drain,posted,_⟩
    have yes : (driver p.returned p.expected).accept v.data = true := by
      rw [posted]
      rfl
    exact ⟨l,f,t,p.returned,calls_iff.mp call,u,_,v,
      AsyncDriver.path_iff.mp (AsyncDriver.path_checked.mpr ⟨drain,yes⟩)⟩
  · rintro ⟨l,f,t,s,run,pass⟩
    have eq := (precise run).1.symm.trans (valid.mp pass)
    have yes : accepts p.returned p.expected = true :=
      (Harness.same_iff _ _).mpr (congrArg Values.Datum.text eq)
    rw [← yes]
    exact result

theorem mismatch (wrong : p.returned ≠ p.expected) :
    Result w mode p false ∧ ¬ Result w mode p true := by
  have no : accepts p.returned p.expected = false := by
    cases h : accepts p.returned p.expected with
    | true => exact False.elim (wrong (Values.Datum.text.inj ((Harness.same_iff _ _).mp h)))
    | false => rfl
  refine ⟨no ▸ result,?_⟩
  intro ok
  obtain ⟨_,_,_,_,run,pass⟩ := effect_iff.mp ok
  exact wrong ((precise run).1.symm.trans (valid.mp pass))

theorem file {Q R : Type} {sys : Flow.System W Q R} {src : String} :
    Pass mode src ↔ Accepted sys w lex parse mode src (fun p => ∀ strict, Result w strict p true) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  exact ⟨fun ready strict => effect_iff.mpr (ready strict),
    fun ready strict => effect_iff.mp (ready strict)⟩

end JsProof.JSCert.Registered.SuperPrefix
