import FlowClassStringCastRequest

/-! Bind a text result from the actual invocation. A caught conversion
    failure continues from its own heap and never creates a text binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCallback.CallFlow (observeResult observe_iff observes_iff)
open Values (Text)
variable {x y : Frame} {out : StringCallback.Trace}

def save (name : String) (v : V) : ProgramCode Unit :=
  .read fun x => .write (x.write name v) (.done ())

theorem save_iff {name v} : Flow.Runs machine (save name v) x () y ↔ y = x.write name v := by
  rw [Flow.Linear.runs_iff]
  exact ⟨fun yes => by cases yes;rfl,fun eq => by cases eq;rfl⟩

def recordResult : Goal → Objects.Completion Text → ProgramCode Unit
  | .text name _,.normal s => save name (.primitive (.text s))
  | .error,.throwValue _ | .typeError,.typeError => .done ()
  | _,_ => .blocked "unexpected exit"

def inspect (a : Application) (g : Goal) : ProgramCode Unit :=
  (application a).bind fun out =>
    (heap.embed (observeResult out.result g.expected)).bind fun _ => recordResult g out.result

theorem inspected_iff {a g} : Flow.Runs machine (inspect a g) x () y ↔ Compared x a g y := by
  rw [inspect,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,_,run,rest⟩
    obtain ⟨ran,rfl⟩ := application_iff.mp run
    obtain ⟨_,_,seen,last⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,check,rfl⟩ := heap.frame.mp seen
    obtain ⟨actual,rfl⟩ := observe_iff.mp check
    refine ⟨out,ran,actual,?_⟩
    cases g with
    | text =>
      cases actual with
      | normal hit =>
        rw [hit] at last
        obtain rfl := save_iff.mp last
        exact ⟨rfl,read_back ..⟩
    | error =>
      cases actual with
      | harness hit _ => rw [hit] at last;cases last;rfl
    | typeError =>
      cases actual with
      | error hit => rw [hit] at last;cases last;rfl
  rintro ⟨out,ran,actual,done⟩
  refine ⟨_,_,application_iff.mpr ⟨ran,rfl⟩,.bind (heap.frame.mpr
    ⟨_,observe_iff.mpr ⟨actual,rfl⟩,rfl⟩) ?_⟩
  cases g with
  | text =>
    cases actual with
    | normal hit => rw [hit];exact save_iff.mpr done.1
  | error =>
    cases actual with
    | harness hit _ => rw [hit,done];exact .done
  | typeError =>
    cases actual with
    | error hit => rw [hit,done];exact .done

theorem compare_iff {a g} : compare x a g = some y ↔ Compared x a g y := by
  refine ⟨compared,?_⟩
  rintro ⟨out,run,actual,done⟩
  rw [compare,ran_iff.mpr run]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (observes_iff.mpr actual)]
  cases g with
  | text =>
    cases actual with
    | normal hit => rw [hit,done.1];rfl
  | error =>
    cases actual with
    | harness hit _ => rw [hit,done];rfl
  | typeError =>
    cases actual with
    | error hit => rw [hit,done];rfl

end JsProof.Test262.StringCast.CastFlow
