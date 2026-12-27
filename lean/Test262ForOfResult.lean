import Test262ForOfResultRead

/-!
Successful histories are in one-to-one correspondence with
complete executable traces. Each loop creates its own record and
invokes the stored method. A TypeError assertion on a non-object
result requires the protocol itself to fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
def check (tasks : List Task) : Bool := (execute .undef tasks).isSome

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts tasks answers, LexedWith lex strict source ts ∧ read ts = some tasks ∧
    History .undef tasks answers

theorem pass_both {raw header body : String} {ts tasks}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some tasks)
    (ok : check tasks = true) (strict : Bool) : Pass strict (script strict raw) := by
  rw [check] at ok
  cases run : execute .undef tasks with
  | none => rw [run] at ok; cases ok
  | some out => exact ⟨ts,tasks,out,lexedWith lex bind comment tokens strict,parsed,
      history_iff.mp run⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts tasks answers, LexedWith lex strict source ts ∧ read ts = some tasks ∧
      check tasks = true ∧ tasks.any hasCheck = true ∧
      answers.length = tasks.length ∧ execute .undef tasks = some answers := by
  obtain ⟨ts,tasks,answers,lexed,parsed,history⟩ := ok
  have computed := history_iff.mpr history
  refine ⟨ts,tasks,answers,lexed,parsed,?_,nonempty parsed,history.length,computed⟩
  rw [check,computed]
  rfl

theorem exactly_one_load {prior t r}
    (observed : Step prior (.loop t) (.iterated r)) :
    ∃ m s, load (t.start prior) = (.ok m,s) ∧
      ∃ count, count ≤ 2 ∧ Execution (engine m t.body) [] count .undef s r ∧
      valid t r = true := by
  cases observed with
  | loop got bounded ran accepted => exact ⟨_,_,got,_,bounded,ran,accepted⟩

theorem valid_protocol_error {prior r method first cmd}
    (observed : Step prior (.loop ⟨method,first,cmd,.throws⟩) (.iterated r)) :
    r.why = .protocol .typeError ∧ r.exit = .raised .typeError := by
  obtain ⟨m,s,_,n,_,run,accepted⟩ := exactly_one_load observed
  have why : r.why = .protocol .typeError := by
    rw [valid] at accepted
    cases h : r.why with
    | protocol e =>
      rw [h] at accepted
      cases e <;> first | rfl | cases accepted
    | exhausted | closed => rw [h] at accepted; cases accepted
  obtain ⟨_,_,_,_,_,last⟩ := run.effects
  rw [Last,why] at last
  exact ⟨why,last.2⟩

theorem history_unique {prior tasks a b}
    (one : History prior tasks a) (other : History prior tasks b) : a = b :=
  Option.some.inj ((history_iff.mpr one).symm.trans (history_iff.mpr other))

end JsProof.Test262.ForOf.ResultAccess
