import FlowClassStringPatternSource
import Test262StringPatternBuild

/-! RegExpCreate allocates the shell before user conversion. A successful
    conversion compiles the source and sets lastIndex to zero, while
    a throwing conversion keeps the current heap and skips both steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBuild.BuildFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Values (Text)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringPattern.PatternFlow (parseText parse_iff)
open RegExpProtocol (Instance)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

def completePlan (i : ObjectId) (s : Text) : OutcomeCode Instance :=
  (parseText s).bind fun pat =>
    (assign i RegExpExec.lastKey zero).bind fun _ => .done (.normal (attach i pat))

def finish (i : ObjectId) : Objects.Completion Text → OutcomeCode Instance
  | .normal s => completePlan i s
  | .throwValue e => .done (.throwValue e)
  | .typeError => .done .typeError

theorem finish_iff {i x t out u} :
    Runs machine (finish i x) t out u ↔ Finish i (x,t) (out,u) := by
  constructor
  · intro call
    cases x with
    | typeError => cases call; exact .failed
    | throwValue => cases call; exact .thrown
    | normal s =>
      obtain ⟨pat,h,read,rest⟩ := Runs.bind_iff.mp call
      obtain ⟨grammar,rfl⟩ := parse_iff.mp read
      obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp rest
      cases done
      exact .normal ⟨pat,grammar,rfl,
        assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp set)⟩
  intro done
  cases done with
  | thrown | failed => exact .done
  | normal complete =>
    obtain ⟨pat,parsed,rfl,set⟩ := complete
    exact .bind (parse_iff.mpr ⟨parsed,rfl⟩)
      (.bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr set)) .done)

def construct (m : Flow.Coercion.Methods State Empty Empty) (ops : Strings.Ops State)
    (v : V) : OutcomeCode Instance :=
  (expectTrue (decide (v ≠ .undef))).bind fun _ =>
    (allocate shell).bind fun i =>
      (Flow.PatternActions.text m ops v).bind (finish i)

theorem construct_iff {m ops} (ok : Flow.Coercion.Models machine m (Strings.Ops.conversion ops))
    {h v out u} :
    Runs machine (construct m ops v) h out u ↔ Made ops h v (out,u) := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨_,start,guarded,rest⟩
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp guarded
    obtain ⟨i,t,created,next⟩ := Flow.Linear.joined.mp rest
    have whereAt : start.allocate shell = (i,t) := Option.some.inj created
    obtain ⟨status,z,converted,done⟩ := Runs.bind_iff.mp next
    have fresh := start.allocate_fresh shell
    have node := start.node_allocate shell
    rw [whereAt] at fresh node
    exact ⟨i,t,(status,z),of_decide_eq_true valid,whereAt,fresh,node,
      (Flow.PatternActions.coerced (ops := ops) ok).mp converted,finish_iff.mp done⟩
  rintro ⟨i,t,⟨status,z⟩,valid,alloc,_,_,converted,done⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨decide_eq_true valid,rfl⟩,
    .bind (Flow.Linear.runs_iff.mpr (congrArg some alloc))
      (.bind ((Flow.PatternActions.coerced (ops := ops) ok).mpr converted) (finish_iff.mpr done))⟩

end JsProof.Test262.StringPatternBuild.BuildFlow
