import JModelArrayJoinStatement
import JModelArrayJoinAbort
import JModelPipeline

/-! Use one trace for the full statement list. Any selected throw test
can be split at the real invocation and replayed with its actual suffix.
The cut lexer is the one used by the original whole-file judgment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (Statement Call initial asValue budget)
variable {xs ys : List Statement} {c : Call} {fault : SearchEffects.Fault}

def Trace (h : Realm) (xs : List Statement) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command xs) h)
    (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace h xs t ↔ JoinScripts.Sequence h xs t :=
  (Flow.Linear.Commands.series_trace (walk:=JoinScripts.execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) xs).trans (JoinScripts.execute_iff h xs t)

theorem append : Trace h (xs ++ ys) t ↔ ∃ u, Trace h xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem caught : Trace h (xs ++ .throws fault c :: ys) t ↔
    ∃ start out failed, Trace h xs start ∧ Runs machine (call c) start out failed ∧
      SearchEffects.matchesError failed fault out = true ∧ Trace failed ys t := by
  rw [append]
  constructor
  · rintro ⟨start,early,later⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons] at later
    obtain ⟨failed,hit,last⟩ := later
    obtain ⟨out,seen,ok⟩ := statement.mp hit
    exact ⟨start,out,failed,early,called.mpr seen,ok,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨start,out,failed,early,seen,ok,last⟩
    refine ⟨start,early,?_⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
    exact ⟨failed,statement.mpr ⟨out,called.mp seen,ok⟩,Flow.VM.execution_iff.mp last⟩

theorem diagnosis (direct : c.method = .join)
    (ok : Trace h (xs ++ .throws fault c :: ys) t) :
    ∃ start r ready out failed work cause,
      Trace h xs start ∧ Runs machine (request c) start r ready ∧
      Runs machine (builtin r.receiver r.args .join) ready out failed ∧
      work ≤ budget ∧ Outcome.map asValue (cause,failed) = (out,failed) ∧
      Failure r.receiver (r.args.head?.getD .undef) ready cause failed work ∧
      SearchEffects.matchesError failed fault out = true ∧ Trace failed ys t := by
  obtain ⟨start,out,failed,pre,step,seen,rest⟩ := caught.mp ok
  obtain ⟨r,ready,input,method⟩ := Runs.bind_iff.mp step
  rw [direct] at method
  have bad : ∀ v, out ≠ .normal v := by
    intro v eq
    cases eq
    cases seen
  obtain ⟨work,cause,bound,same,stop⟩ := interrupted method bad
  exact ⟨start,r,ready,out,failed,work,cause,pre,input,method,bound,same,stop,seen,rest⟩

def Checked (xs : List Statement) :=
  xs ≠ [] ∧ JoinScripts.admitted xs = true ∧ ∃ t, Trace initial xs t

theorem checked_iff : Checked xs ↔ xs ≠ [] ∧ JoinScripts.Completes xs :=
  ⟨fun ⟨ne,allowed,_,tr⟩ => ⟨ne,allowed,_,trace_iff.mp tr⟩,
   fun ⟨ne,allowed,_,tr⟩ => ⟨ne,allowed,_,trace_iff.mpr tr⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {strict : Bool} :
    JoinScripts.Pass strict src ↔
    ∃ a b, Accepted sys s (ArrayLines.lexCut a b) JoinScripts.parse strict src Checked := by
  constructor
  · rintro ⟨a,b,ts,xs,lex,parsed,done⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,xs,lex,parsed,checked_iff.mpr done⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,xs,lex,parsed,done⟩ := accepted_iff.mp ok
    exact ⟨a,b,ts,xs,lex,parsed,checked_iff.mp done⟩

end JsProof.JSCert.Registered.ArrayJoinVM
