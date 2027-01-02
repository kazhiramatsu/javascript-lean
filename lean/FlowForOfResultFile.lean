import FlowForOfResultSeries
import Test262ForOfResult

/-!
The VM computes the last binding along with the exact answer stream.
The original history forgets the final binding, which is nevertheless
recoverable from its answers and the incoming value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResultComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Exit Pull Scalar Final Fault)
open ForOf.ResultAccess (Access Operand Event Shape Slot Base flag)
open ForOf.ResultAccess (Method Trial Command Expect)
open ForOfComposition (Actions Models Execution)
variable {s t : World}
open ForOf.ResultAccess (Task Answer Step valid)
variable {prior after : Scalar} {task : Task} {ts more : List Task}
  {answer : Answer} {answers : List Answer}


open ForOf.ResultAccess (lex read check execute hasCheck)

def last (prior : Scalar) (xs : List Answer) := xs.foldl Answer.carry prior

theorem history_iff : Trace (run ts) prior answers after ↔
    ForOf.ResultAccess.History prior ts answers ∧ after = last prior answers := by
  induction ts generalizing prior answers with
  | nil =>
    rw [run,Flow.Events.compile,done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩;exact ⟨.done,rfl⟩
    · rintro ⟨h,eq⟩;cases h;exact ⟨rfl,eq.symm⟩
  | cons x xs ih =>
    rw [run,Flow.Events.compile,bind_iff]
    constructor
    · rintro ⟨first,mid,h,more⟩
      obtain ⟨head,rfl⟩ := step_iff.mp h
      obtain ⟨rest,u,tail,done⟩ := bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := done_iff.mp done
      obtain ⟨ok,final⟩ := ih.mp tail
      exact ⟨.more head ok,final⟩
    · rintro ⟨h,eq⟩
      cases h with
      | more head tail =>
        exact ⟨_,_,step_iff.mpr ⟨head,rfl⟩,bind_iff.mpr ⟨_,_,ih.mpr ⟨tail,eq⟩,
          done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def Observed (ts : List Task) (answers : List Answer) :=
  Trace (run ts) .undef answers (last .undef answers)

theorem observed_iff :
    Observed ts answers ↔ ForOf.ResultAccess.History .undef ts answers := by
  rw [Observed,history_iff,and_iff_left rfl]

theorem check_iff : check ts = true ↔ ∃ answers, Observed ts answers := by
  rw [check]
  constructor
  · cases eq : execute .undef ts with
    | none => intro h;cases h
    | some results =>
      exact fun _ => ⟨results,observed_iff.mpr (ForOf.ResultAccess.history_iff.mp eq)⟩
  · rintro ⟨xs,ok⟩
    rw [ForOf.ResultAccess.history_iff.mpr (observed_iff.mp ok)];rfl

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts tasks answers, LexedWith lex strict source ts ∧ read ts = some tasks ∧
    Observed tasks answers

theorem pass_iff {strict source} :
    Pass strict source ↔ ForOf.ResultAccess.Pass strict source :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts tasks}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some tasks)
    (ok : check tasks = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨answers,tr⟩ := check_iff.mp ok
  exact ⟨ts,tasks,answers,lexedWith lex bind comment tokens strict,parsed,tr⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts tasks answers, LexedWith lex strict source ts ∧ read ts = some tasks ∧
      check tasks = true ∧ tasks.any hasCheck = true ∧
      answers.length = tasks.length ∧ execute .undef tasks = some answers :=
  ForOf.ResultAccess.replay (pass_iff.mp ok)

theorem exactly_one_load {trial r}
    (tr : Trace (step (.loop trial)) prior (.iterated r) after) :
    ∃ m s, Trace load (trial.start prior) (.ok m) s ∧
      ∃ count, count ≤ 2 ∧ Execution (machine m trial.body) [] count .undef s r ∧
      valid trial r = true := by
  obtain ⟨m,s,got,n,le,ran,accepted⟩ := ForOf.ResultAccess.exactly_one_load (step_iff.mp tr).1
  exact ⟨m,s,trace_iff.mpr ((load_eq _).trans (congrArg some got)),n,le,
    (ForOfComposition.execution_iff (model ..)).mpr ran,accepted⟩

end JsProof.Test262.ForOfResultComposition
