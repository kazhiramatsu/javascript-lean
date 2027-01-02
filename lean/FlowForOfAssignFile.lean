import FlowForOfAssignLoop
import Test262ForOfAssign

/-!
The observer receives the outcome of the full two-pull or one-pull
program. A checked report determines the exact legacy assignment or
setter effect as well as the cleanup path in the VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfAssignComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf (Scalar Exit Final ReturnResult)
open ForOf.Target (Atom Field receiver reason accessor calls world key Single)
open ForOfComposition (Execution Models Actions Closing Implements)
variable {s t : World} {x : Scalar} {lhs : Lhs} {b : Bool} {v : Atom}
open ForOf.Target (Event prepare failed exception answer)
variable {reply : ReturnResult} {r : Final World}

abbrev Program := ForOf.Target.Program
open ForOf.Target (lex read check complete)
open ForOfComposition (execute execute_eq)
variable {strict : Bool} {p : Program} {source : String}

def scriptBody : Program → Query.Op Unit
  | .assigned left value want count =>
      (execute (single left value count.isSome) [] 2 .undef {}).bind fun result =>
        require (result.state.result = some (.primitive want.datum)) <|
          require (result.state.visits = count.getD 1) (.done ())
  | .setter nested value visits returns =>
      (execute (engine nested value .primitive) [] 1 .undef {}).bind fun result =>
        require (result.exit = exception) <|
          require (result.state.visits = visits) <|
          require (result.state.returns = returns) (.done ())

theorem check_iff : check p = true ↔ Trace (scriptBody p) () () () := by
  rw [Trace,Query.trace]
  cases p with
  | assigned left value want count =>
    rw [scriptBody,Query.bind,execute_eq (single_model ..),check]
    change (match ForOf.Target.success left value count.isSome with
      | some output => decide (output.state.result = some (.primitive want.datum) ∧
        output.state.visits = count.getD 1)
      | none => false) = true ↔ (ForOf.Target.success left value count.isSome >>= _) = _
    rw [ForOf.Target.success_exact]
    dsimp only [Bind.bind,Option.bind]
    rw [decide_eq_true_eq,← Query.trace,Flow.VM.execution_iff,require_iff,require_iff]
    exact and_congr Iff.rfl ⟨fun eq => ⟨eq,.done⟩,And.left⟩
  | setter nested value visits returns =>
    rw [scriptBody,Query.bind,execute_eq (model ..),check]
    change (match ForOf.Target.failure nested value with
      | some output => decide (output.exit = exception ∧ output.state.visits = visits ∧
        output.state.returns = returns)
      | none => false) = true ↔ (ForOf.Target.failure nested value >>= _) = _
    rw [ForOf.Target.failure_exact]
    dsimp only [Bind.bind,Option.bind]
    rw [decide_eq_true_eq,← Query.trace,Flow.VM.execution_iff,require_iff,require_iff,require_iff]
    exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun eq => ⟨eq,.done⟩,And.left⟩)

theorem observed_iff :
    Trace (scriptBody p) () () () ↔ ForOf.Target.Observed p :=
  check_iff.symm.trans ForOf.Target.check_iff

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ read ts = some p ∧ Trace (scriptBody p) () () ()

theorem pass_iff : Pass strict source ↔ ForOf.Target.Pass strict source :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ read ts = some p ∧ check p = true :=
  ForOf.Target.replay (pass_iff.mp ok)

theorem successful {want : Scalar} {count : Option Nat}
    (tr : Trace (scriptBody (.assigned lhs x want count)) () () ()) :
    Trace (assign lhs (.primitive x.datum)) () (.primitive want.datum) () ∧
      Execution (single lhs x count.isSome) [] 2 .undef {} (ForOf.Target.complete x count.isSome) ∧
      count.getD 1 = 1 := by
  obtain ⟨value,exec,n⟩ := observed_iff.mp tr
  exact ⟨assign_iff.mpr value,(ForOfComposition.execution_iff (single_model ..)).mpr exec,n⟩

theorem failed_head {visits returns : Nat}
    (tr : Trace (scriptBody (.setter b x visits returns)) () () ()) :
    let before := prepare b (({} : World).emit .outerNext)
    Trace (put (key "attr") (.primitive x.datum)) (world accessor before)
      (.throwValue reason) (world accessor (failed x before)) ∧
    Execution (engine b x .primitive) [] 1 .undef {} (answer b x {}) ∧
    visits = 0 ∧ returns = 1 := by
  obtain ⟨_,hit,exec,n,k⟩ := observed_iff.mp tr
  exact ⟨put_iff.mpr hit,(ForOfComposition.execution_iff (model ..)).mpr exec,n,k⟩

end JsProof.Test262.ForOfAssignComposition
