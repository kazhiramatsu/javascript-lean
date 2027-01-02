import JModelAsyncNameStart

/-!
The source controls the call form and direct eval requirement. The
client either appends the synchronous observations or executes an
exact FIFO history through the terminal test reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncName
open Flow.Linear AsyncMachine Test262
open AsyncNamedScope (Machine Event Report expectedEvents prepare trace jobs Quiescent)

variable {W : Type} {w : W} {g c strict : Bool} {r : Report} {es : List Event}

def asyncClient (w : W) (g c : Bool) (r : Report) (es : List Event) :=
  ∃ first last seen, Started w g r first ∧
    QueueComposition.Executes (AsyncFifo.beside (fifo g c r)) (w,first) seen (w,last) ∧
    seen.length = jobs g c ∧ Quiescent last ∧ last.events = es

theorem async_iff : asyncClient w g c r es ↔
    (prepare g r >>= trace g c r (jobs g c)) = some es := by
  constructor
  · rintro ⟨first,last,seen,begin,drain,len,quiet,events⟩
    rw [started.mp begin]
    exact AsyncNamedScope.trace_iff.mpr
      ⟨last,execution.mpr ⟨seen,drain,len,quiet⟩,events⟩
  · intro h
    obtain ⟨first,begin,tail⟩ := GeneratorMeta.unpack h
    obtain ⟨last,jobs,events⟩ := AsyncNamedScope.trace_iff.mp tail
    obtain ⟨seen,drain,len,quiet⟩ := (execution (w:=w)).mp jobs
    exact ⟨first,last,seen,started.mpr begin,drain,len,quiet,events⟩

def syncClient (g c : Bool) (r : Report) : Code (List Event) Unit :=
  (emit fun es => ((),es ++ (if g then [Event.suspendedStart,.advance,.enter] else [.enter]))).bind
    fun _ => .read fun entered =>
      fetch (AsyncNamedScope.compare c r) fun suffix => .write (entered ++ suffix) (.done ())

theorem sync_iff :
    Ends (Cell.right.embed (syncClient g c r)) (w,[]) () (w,es) ↔
    (AsyncNamedScope.compare c r >>= fun tail =>
      some ((if g then [Event.suspendedStart,.advance,.enter] else [.enter]) ++ tail)) = some es := by
  rw [preserved,and_iff_right rfl,relation,runs_iff,syncClient,sequence,emit_effect]
  simp only [Option.bind_eq_bind,Option.bind_some,effect,Flow.Linear.lookup,List.nil_append]
  cases AsyncNamedScope.compare c r <;> constructor <;> intro h <;> cases h <;> rfl

variable {p : AsyncNamedScope.Program}

def client (w : W) (p : AsyncNamedScope.Program) (r : Report) (es : List Event) :=
  if p.asynchronous then asyncClient w p.generator p.catchError r es
  else Ends (Cell.right.embed (syncClient p.generator p.catchError r)) (w,[]) () (w,es)

theorem client_iff : client w p r es ↔ AsyncNamedScope.execute p r = some es := by
  rw [client,AsyncNamedScope.execute]
  cases p.asynchronous with
  | false => exact sync_iff
  | true => exact async_iff

def executes (w : W) (strict : Bool) (p : AsyncNamedScope.Program) (es : List Event) :=
  ∃ report, Called w strict p.site report ∧ client w p report es

theorem executes_iff : executes w strict p es ↔ AsyncNamedScope.run strict p = some es := by
  rw [AsyncNamedScope.run]
  constructor
  · rintro ⟨report,begin,after⟩
    rw [called.mp begin]
    exact client_iff.mp after
  · intro ok
    obtain ⟨report,invoke,tail⟩ := GeneratorMeta.unpack ok
    exact ⟨report,called.mpr invoke,client_iff.mpr tail⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {asyn code : Bool} {src : String} :
    AsyncNamedScope.Pass asyn strict code src ↔
    Accepted sys w AsyncNamedScope.lexAll AsyncNamedScope.parse strict src
      (fun p => p.asynchronous = asyn ∧ (p.site = .directEval ↔ code = true) ∧
        p.catchError = strict ∧ executes w strict p (expectedEvents asyn p.generator strict)) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => executes_iff.symm

end JsProof.JSCert.Registered.AsyncName
