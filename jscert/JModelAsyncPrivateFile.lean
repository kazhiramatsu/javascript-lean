import JModelAsyncPrivateQueue

/-!
Connect entry and the concrete queue. The stage relation allows an
empty suffix with pending jobs. Finishing the client rules that out
and requires exactly one report and fulfillment of all capabilities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.PrivateMethod
open Test262 AsyncMachine
open AsyncPrivateCall (Queue Role finished sequence)

variable {W : Type} {w : W} {p : AsyncPrivateCall.Program} {ctx : AsyncPrivateCall.Context}
  {s t : Queue}

theorem unfinished (pending : s.ledger.queue ≠ []) :
    AsyncPrivateCall.Runs p ctx s [] s ∧ ¬ Drained w p ctx s [] s ∧ finished s ≠ true :=
  ⟨.stop,fun h => pending (drained_iff.mp h).2,
    fun h => pending (AsyncPrivateCall.quiescent h).2.1⟩

theorem generator {who : Role} {id dest : Nat} {r : Async.Outcome}
    (gen : p.form.generatorBody = true)
    (step : (queue p ctx).handle s (.compare who id dest,r) = some t) :
    r = .fulfilled (.object id) ∧
      Classes.lookup id s.results = some ⟨p.wants who,true⟩ := by
  have extracted := (AsyncPrivateCall.compared (ctx := ctx) step).1
  rw [gen] at extracted
  exact AsyncPrivateCall.generator_result extracted

theorem outside {dest : Nat}
    (step : (queue p ctx).handle s (.outside dest,AsyncPrivateCall.undef) = some t) :
    AsyncPrivateCall.readRef ctx.world ctx.c = some ctx.fn ∧
    ∃ inner u, Changes w (AsyncPrivateCall.issue p .outside) s.ledger inner u ∧
      inner ≠ dest ∧ t.ledger.queue = u.queue ++ [(.assimilate dest,.fulfilled (.promise inner))] := by
  obtain ⟨seen,inner,u,call,rest⟩ :=
    AsyncPrivateCall.return_adopted (p := p) (ctx := ctx) (q := s) (target := dest) (next := t) step
  exact ⟨seen,inner,u,changes_iff.mpr call,rest⟩

def Result (w : W) (p : AsyncPrivateCall.Program) :=
  ∃ ctx s t, Entry w p ctx s ∧ Drained w p ctx ⟨s,[],false⟩ (sequence p.form) t ∧
    Checks w (finished t) ∧ (sequence p.form).count .report = 1 ∧
    t.reported = true ∧ t.ledger.queue = [] ∧ t.ledger.unhandled = [] ∧
    ∀ id, id < t.ledger.fresh → ∃ v, t.ledger.lookup id = some (.settled (.fulfilled v))

theorem result_iff : Result w p ↔ AsyncPrivateCall.Effects p := by
  constructor
  · rintro ⟨c,l,q,start,run,check,_⟩
    exact ⟨c,l,q,entry_iff.mp start,(drained_iff.mp run).1,checks_iff.mp check⟩
  · rintro ⟨c,l,q,start,run,check⟩
    have settled := AsyncPrivateCall.quiescent check
    exact ⟨c,l,q,entry_iff.mpr start,drained_iff.mpr ⟨run,settled.2.1⟩,
      checks_iff.mpr check,AsyncPrivateCall.reports_once p.form,settled⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    AsyncPrivateCall.Pass mode src ↔ Accepted sys w AsyncPrivateCall.lex AsyncPrivateCall.parse
      mode src (Result w) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => result_iff.symm

end JsProof.JSCert.Registered.PrivateMethod
