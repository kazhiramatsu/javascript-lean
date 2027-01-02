import FlowClassStringReplaceArguments

/-! Bind the returned result before reading it back for the assertion.
    Direct calls preserve every variable. Later applications see the
    updated binding, including when it shadows a previous value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplace.ReplaceFlow
open Objects
open Objects.Strings.Replacement
open Values (Text Datum)
open Flow.Linear (Code effect sequence machine fetch insist Confirms expectTrue)
open Flow.Linear.Query (Reads)
open Flow.TextReplacement (findAll indices fill filled)
variable {W : Type}

def store (name : String) (d : Datum) : Code Env Unit :=
  .read fun env => .write (assign env name d) (.done ())

def reread (name : String) (got want : Text) : Code Env Unit :=
  (store name (.text got)).bind fun _ =>
    (lookupAtom id (.read name)).bind fun value => expectTrue (decide (value = .text want))

theorem store_iff {name d env t} :
    Flow.Runs machine (store name d) env () t ↔ t = assign env name d := by
  rw [Flow.Linear.runs_iff]
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem reread_iff {name got want env t} :
    Flow.Runs machine (reread name got want) env () t ↔
      got = want ∧ t = assign env name (.text got) := by
  rw [Flow.Linear.runs_iff,reread,sequence]
  change effect ((lookupAtom id (.read name)).bind _) (assign env name (.text got)) = _ ↔ _
  rw [sequence,atom_effect,Atom.eval,id_eq,read_updated]
  dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,(Confirms.test ..).run]
  constructor
  · rintro ⟨eq,rfl⟩
    exact ⟨Datum.text.inj (of_decide_eq_true eq),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨decide_eq_true rfl,rfl⟩

def command (limited : Bool) : Statement → Code Env Unit
  | .bind name d => store name d
  | .observe name a want => (application limited id a).bind fun got => reread name got want
  | .direct a want => (application limited id a).bind fun got => expectTrue (decide (got = want))

theorem command_iff {stmt env t} :
    Flow.Runs machine (command false stmt) env () t ↔ Step env stmt t := by
  constructor
  · intro ran
    cases stmt with
    | bind =>
      rw [store_iff.mp ran]
      exact .bind
    | direct =>
      obtain ⟨_,_,call,read⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨ok,rfl⟩ := invocation.mp call
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp read
      cases of_decide_eq_true eq
      exact .direct ok
    | observe =>
      obtain ⟨_,_,call,read⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨ok,rfl⟩ := invocation.mp call
      obtain ⟨rfl,rfl⟩ := reread_iff.mp read
      exact .observe ok (read_updated ..)
  intro valid
  cases valid with
  | bind => exact store_iff.mpr rfl
  | direct ok =>
    exact .bind (invocation.mpr ⟨ok,rfl⟩) ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
  | observe ok _ => exact .bind (invocation.mpr ⟨ok,rfl⟩) (reread_iff.mpr ⟨rfl,rfl⟩)

theorem command_checked {stmt env t} :
    Flow.Runs machine (command true stmt) env () t ↔ step env stmt = some t := by
  cases stmt with
  | bind => exact store_iff.trans ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩
  | direct a want =>
    rw [command,Flow.Runs.bind_iff,step]
    constructor
    · rintro ⟨got,u,call,seen⟩
      obtain ⟨run,rfl⟩ := bounded.mp call
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp seen
      rw [id_eq] at run
      rw [run]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left (of_decide_eq_true eq)]
      rfl
    intro ok
    obtain ⟨got,run,rest⟩ := Assign.bind_some_iff.mp ok
    by_cases eq : got = want
    · rw [ite_eq_left eq] at rest
      cases rest
      exact ⟨got,env,bounded.mpr ⟨run,rfl⟩,(Confirms.test ..).run.mpr ⟨decide_eq_true eq,rfl⟩⟩
    rw [ite_eq_right eq] at rest
    cases rest
  | observe name a want =>
    rw [command,Flow.Runs.bind_iff,step]
    constructor
    · rintro ⟨got,u,call,seen⟩
      obtain ⟨run,rfl⟩ := bounded.mp call
      obtain ⟨rfl,rfl⟩ := reread_iff.mp seen
      rw [id_eq] at run
      rw [run]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left rfl]
      rfl
    intro ok
    obtain ⟨got,run,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    by_cases eq : got = want
    · rw [ite_eq_left eq] at rest
      cases rest
      exact ⟨got,env,bounded.mpr ⟨run,rfl⟩,reread_iff.mpr ⟨eq,rfl⟩⟩
    rw [ite_eq_right eq] at rest
    cases rest

end JsProof.Test262.StringReplace.ReplaceFlow
