import FlowClassCountResult

/-! Set lastIndex before the optional counter reset. The same receiver and setup heap feed both exec and its checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCount.CountFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Values (Datum)
open RegExpCursor (Context initial)
open RegExpCursor.CursorFlow (literalFields record_effect examine examine_effect observed_iff
  member member_iff member_effect)
open RegExpExecArguments.CallFlow (counted_iff)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff create create_effect)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpExec (lastKey)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {h t : World} {k i : ObjectId} {x : Row} {p : Program} {c : Context} {name : String}
  {v : Datum} {out : Objects.Completion V} {clear : Bool} {xs ys : List Item}

def resetPlan (name : String) (clear : Bool) : Code Unit :=
  .read fun h => .write (if clear then reset h name else h) (.done ())

def argument (x : Row) : Code V := .done (.primitive (.text x.input))

theorem argument_effect (x h) : effect (argument x) h = RegExpCursor.argument x.input h := rfl

def request (c : Context) (name : String) (k : ObjectId) (clear : Bool) (x : Row) :=
  (assign c.id lastKey (.object k)).bind fun _ =>
  (resetPlan name clear).bind fun _ =>
  (member c .exec (argument x)).bind (inspect c.id k name x)

theorem request_iff : Runs machine (request c name k clear x) h () t ↔ Ran c h name k clear x t := by
  constructor
  · intro ok
    obtain ⟨_,u,stored,rest⟩ := Runs.bind_iff.mp ok
    have write := (Flow.Linear.Commands.exact_run (assign_effect ..)).mp stored
    obtain ⟨_,w,cleared,ran⟩ := Runs.bind_iff.mp rest
    rw [resetPlan,Runs.read_iff,Runs.write_iff,Runs.done_iff] at cleared
    cases cleared.2
    obtain ⟨ans,_,call,test⟩ := Runs.bind_iff.mp ran
    obtain ⟨seen,rfl⟩ := (check_result ..).run.mp test
    exact ⟨u,ans,assigned.mp write,Objects.get_iff.mpr
      ((RegExpMatchSnapshot.committed write).read_back StringScripts.getter _ 2),
      (member_iff (argument_effect x)).mp call,result_iff.mp seen⟩
  rintro ⟨u,ans,stored,_,call,seen⟩
  exact .bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr stored))
    (.bind (.read (.write .done)) (.bind ((member_iff (argument_effect x)).mpr call)
      ((check_result ..).run.mpr ⟨result_iff.mpr seen,rfl⟩)))

theorem step_iff : step c h name k clear x = some t ↔ Ran c h name k clear x t := by
  refine ⟨ran,?_⟩
  rintro ⟨u,ans,stored,_,call,seen⟩
  have invocation := Flow.Linear.runs_iff.mp ((member_iff (argument_effect x)).mpr call)
  rw [member_effect (argument_effect x)] at invocation
  rw [step,assigned.mpr stored]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [invocation]
  dsimp only [Option.bind_some]
  rw [ite_eq_left (result_iff.mpr seen)]

end JsProof.Test262.RegExpCount.CountFlow
