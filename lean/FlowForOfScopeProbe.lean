import FlowForOfScopePrepare
import FlowLinearQueryChecks

/-!
Run the optional iteration before invoking each retained function.
The VM obtains the post-loop state without the expected probe answers,
so a suffix of checks can be evaluated against the same state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}
open ForOf.Lexical (Table Totals)
open ForOf.Lexical (Action EmptyResult)
open ForOf.Lexical (Experiment Pattern Probe Statement Expr Site Timing)
variable {p : Experiment} {s : World}


open ForOf.Lexical (perform)

def statement (env : Environment) (item : Statement) : Code World Unit :=
  match item with
  | .capture => save .body env
  | .reassign v => (writeOuter v).bind fun _ => save .body env

theorem statement_eq (env : Environment) (item : Statement) (s : World) :
    effect (statement env item) s = some ((),ForOf.Lexical.statement env s item) := by
  cases item <;> rfl

def iteration (p : Experiment) : Code World Unit :=
  match p.iteration with
  | none => .done ()
  | some (es,body) =>
    (Flow.Events.compile (evaluate (temporary globals p.pattern.binds)) es).bind fun values =>
    (bindPattern p.pattern values).bind fun frame => statement frame body

def run (p : Experiment) := (prepare p).bind fun _ => iteration p

theorem run_eq (p : Experiment) :
    effect (run p) (initial p.before) = some ((),perform p) := by
  rw [run,sequence,prepare_eq,iteration,perform]
  cases p.iteration with
  | none => rfl
  | some pair =>
    obtain ⟨es,body⟩ := pair
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,row_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,bind_eq]
    exact statement_eq _ _ _

def invoke (s : World) (f : Option Closure) : Query.Op Answer :=
  fetch f fun c => late s.memory (LexicalMemory.invoke c)

def callSite (s : World) : Site → Query.Op Answer
  | .before => invoke s s.before
  | .expr => invoke s s.expr
  | .decl => invoke s s.decl
  | .body => invoke s s.body
  | .current => late s.memory (LexicalMemory.load globals)

theorem call_eq_site (s : World) (site : Site) :
    Query.eval (callSite s site) = s.call site := by
  cases site with
  | current => exact late_read _ _
  | _ =>
    rw [callSite,invoke,Query.lookup,ForOf.Lexical.State.call]
    exact continue_eq (late_invocation s.memory)

def checkProbe (s : World) (q : Probe) :=
  Query.compare (callSite s q.site) (.done q.expected) fun found expected => decide (found = expected)

theorem probe_iff (s : World) (q : Probe) :
    Query.eval (checkProbe s q) = some () ↔ Probe.test s q = true := by
  rw [checkProbe,Query.compare_iff,call_eq_site,Probe.test,decide_eq_true_eq]
  cases s.call q.site with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some a => rw [Option.some.injEq];exact ⟨of_decide_eq_true,decide_eq_true⟩

def inspect (p : Experiment) (checks : List Probe) : Query.Op Unit :=
  (isolate (initial p.before) (run p)).bind fun result =>
    Flow.Series.compile (checkProbe result.2) checks

theorem inspect_iff {qs : List Probe} :
    Trace (inspect p qs) () () () ↔
      ∀ q ∈ qs, (perform p).call q.site = some q.expected := by
  rw [Trace,Query.trace,inspect,Query.bind,Query.run,run_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.every (probe_iff _),Values.checked_all]
  exact forall_congr' fun _ => imp_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩

end JsProof.Test262.ForOfScopeComposition
