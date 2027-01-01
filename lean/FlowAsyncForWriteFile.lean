import FlowAsyncForWriteAccept

/-! The effective Script and helper choice are fixed. The semantic
    statement uses arbitrary finite traces. Only the checker imposes the
    six-job bound. Preserve the prior postcondition on the very same
    assigned store, observed state, promise results and ordered history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

variable {strict helpers : Bool} {p : AsyncForWrite.Program} {t : World} {jobs : List Job}

theorem original_iff :
    Execution strict helpers p jobs t ↔
      ∃ first, AsyncForWrite.Execution p strict helpers first jobs t := by
  rw [execution_iff,evaluates_iff]
  constructor
  · rintro ⟨⟨first,start,steps⟩,ok⟩
    exact ⟨first,start,steps,ok⟩
  · rintro ⟨first,run⟩
    exact ⟨⟨first,run.start,run.steps⟩,run.accepted⟩

def Success (strict helpers : Bool) (p : AsyncForWrite.Program) :=
  ∃ history t, Execution strict helpers p history t

theorem success_iff : Success strict helpers p ↔ p.Passes strict helpers := by
  constructor
  · rintro ⟨history,t,trace⟩
    obtain ⟨first,run⟩ := original_iff.mp trace
    exact ⟨first,history,t,run⟩
  · rintro ⟨first,history,t,run⟩
    exact ⟨history,t,original_iff.mpr ⟨first,run⟩⟩

theorem checked_iff :
    p.check strict helpers = true ↔
      ∃ history t, Execution strict helpers p history t ∧ history.length ≤ 6 := by
  rw [AsyncForWrite.Program.check]
  constructor
  · cases run : p.run strict helpers 6 with
    | none => intro bad; cases bad
    | some t =>
      rw [Option.any_some,Bool.and_eq_true]
      rintro ⟨valid,done⟩
      obtain ⟨history,exec,bound⟩ := (run_iff _).mp run
      exact ⟨_,_,execution_iff.mpr
        ⟨exec,valid,t.core.verdict_iff.mp (of_decide_eq_true done)⟩,bound⟩
  · rintro ⟨history,t,run,bound⟩
    obtain ⟨exec,valid,ok⟩ := execution_iff.mp run
    rw [(exec.budget _).mpr bound,Option.any_some,Bool.and_eq_true]
    exact ⟨valid,decide_eq_true (t.core.verdict_iff.mpr ok)⟩

theorem modes_iff {modes : Destructuring.Write.Modes} : p.all modes helpers = true ↔
    ∀ strict, modes.includes strict = true →
      ∃ history t, Execution strict helpers p history t ∧ history.length ≤ 6 := by
  rw [AsyncForWrite.all_iff]
  exact ⟨fun h b req => checked_iff.mp (h b req),
    fun h b req => checked_iff.mpr (h b req)⟩

theorem Execution.effects (trace : Execution strict helpers p jobs t) :
    ∃ first r d final, AsyncForWrite.Post p strict helpers first jobs t r d final ∧
      final.heap = d.heap ∧
      ∀ x, x ≠ "arguments" → Destructuring.global final x = Destructuring.global d x := by
  obtain ⟨first,run⟩ := original_iff.mp trace
  obtain ⟨r,d,final,post⟩ := run.effects
  exact ⟨first,r,d,final,post,post.heap,fun _ => post.writes⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncForWrite.lexAll strict effective ts ∧
    AsyncForWrite.parse ts = some p ∧ Success strict helpers p

theorem pass_iff {raw : String} :
    Pass helpers strict raw ↔ AsyncForWrite.Pass helpers strict raw :=
  ⟨fun ⟨ts,q,l,r,ok⟩ => ⟨ts,q,l,r,success_iff.mp ok⟩,
   fun ⟨ts,q,l,r,ok⟩ => ⟨ts,q,l,r,success_iff.mpr ok⟩⟩

theorem pass {helpers : Bool} {src header body : String} {ts : AsyncForWrite.Tokens}
    {p : AsyncForWrite.Program} {modes : Destructuring.Write.Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : AsyncForWrite.lexAll body = .ok ts) (parsed : AsyncForWrite.parse ts = some p)
    (checked : p.all modes helpers = true) (strict : Bool) (req : modes.includes strict = true) :
    Pass helpers strict (script strict src) := by
  obtain ⟨history,t,run,_⟩ := modes_iff.mp checked strict req
  exact ⟨ts,p,lexedWith _ bind comment tokenized strict,parsed,history,t,run⟩

theorem Pass.effects {raw : String} (ok : Pass helpers strict raw) :
    ∃ ts p first history t r d final, LexedWith AsyncForWrite.lexAll strict raw ts ∧
      AsyncForWrite.parse ts = some p ∧ Execution strict helpers p history t ∧
        AsyncForWrite.Post p strict helpers first history t r d final := by
  obtain ⟨ts,q,lex,read,jobs,t,run⟩ := ok
  obtain ⟨first,r,d,final,post,_,_⟩ := run.effects
  exact ⟨ts,q,first,jobs,t,r,d,final,lex,read,run,post⟩

end JsProof.Test262.AsyncForWriteComposition
