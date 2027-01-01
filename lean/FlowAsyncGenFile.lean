import FlowAsyncGenAccept

/-! Unbounded terminating executions for complete effective scripts.
    The concrete checker supplies one bounded witness. Accepted longer
    histories need not be recognized by that checker. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def Success (p : AsyncGen.Program) := ∃ history last, Execution p history last

theorem success_iff : Success p ↔ p.Passes := by
  constructor
  · rintro ⟨jobs,t,run⟩
    obtain ⟨exec,ok⟩ := execution_iff.mp run
    obtain ⟨s,init,drain⟩ := evaluates_iff.mp exec
    exact ⟨s,t,init,quiesces_iff.mp ⟨jobs,drain⟩,ok⟩
  · rintro ⟨s,t,init,quiet,ok⟩
    obtain ⟨jobs,drain⟩ := quiesces_iff.mpr quiet
    exact ⟨jobs,t,execution_iff.mpr ⟨evaluates_iff.mpr ⟨s,init,drain⟩,ok⟩⟩

theorem checked_iff :
    p.check = true ↔ ∃ history last, Execution p history last ∧ history.length ≤ 128 := by
  unfold AsyncGen.Program.check
  constructor
  · cases run : p.run 128 with
    | none => intro bad; cases bad
    | some t =>
      intro ok
      obtain ⟨history,exec,bound⟩ := (run_iff _).mp run
      exact ⟨_,_,execution_iff.mpr ⟨exec,t.verdict_iff.mp (of_decide_eq_true ok)⟩,bound⟩
  · rintro ⟨history,t,run,bound⟩
    obtain ⟨exec,ok⟩ := execution_iff.mp run
    rw [(exec.budget _).mpr bound,Option.any_some]
    exact decide_eq_true (t.verdict_iff.mpr ok)

theorem rejected (run : Evaluates p jobs t) (bad : ¬ AsyncGen.Accepted t) :
    ¬ Success p := by
  rintro ⟨other,last,done⟩
  obtain ⟨that,ok⟩ := execution_iff.mp done
  cases (run.unique that).2
  exact bad ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncGen.lexAll strict effective ts ∧
    AsyncGen.parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {raw : String} :
    Pass strict raw ↔ AsyncGen.Pass strict raw :=
  ⟨fun ⟨ts,q,l,r,h⟩ => ⟨ts,q,l,r,success_iff.mp h⟩,
   fun ⟨ts,q,l,r,h⟩ => ⟨ts,q,l,r,success_iff.mpr h⟩⟩

theorem pass {src header body : String} {ts : AsyncGen.Tokens} {p : AsyncGen.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : AsyncGen.lexAll body = .ok ts) (parsed : AsyncGen.parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) := by
  obtain ⟨jobs,t,run,_⟩ := checked_iff.mp checked
  exact ⟨ts,p,lexedWith AsyncGen.lexAll bind comment tokenized strict,parsed,jobs,t,run⟩

theorem Pass.effects {strict : Bool} {raw : String} (h : Pass strict raw) :
    ∃ ts q history t, LexedWith AsyncGen.lexAll strict raw ts ∧
      AsyncGen.parse ts = some q ∧ Execution q history t ∧ Measured q t ∧
      Async.GoodEvents t.host.trace ∧ AsyncGen.Accepted t ∧
      ∀ n, q.run n = some t ↔ history.length ≤ n := by
  obtain ⟨ts,q,lex,parsed,history,t,run⟩ := h
  obtain ⟨exec,ok⟩ := execution_iff.mp run
  obtain ⟨first,init,drain⟩ := evaluates_iff.mp exec
  have quiet := quiesces_iff.mp ⟨history,drain⟩
  exact ⟨ts,q,history,t,lex,parsed,run,measured init quiet,
    good_events init quiet ok,ok,exec.budget⟩

end JsProof.Test262.AsyncGenComposition
