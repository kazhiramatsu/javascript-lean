import FlowClassRegExpThrow

/-! Abrupt completion suppresses the optional exec suffix. The two
    source contexts consume the actual error object with their own
    constructor or prototype test on the post-throw heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalid.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open RegExpConstructor (protoKey raw)
open RegExpSyntaxError (Verdict)
open RegExpFault (Input fault)
open StringScripts.StringFlow (allocate)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def prelude : Route → Code Unit
  | .assertThrows => path [syntaxName,regexpName]
  | .catchError _ => path [harnessName,regexpName]

theorem prelude_effect (route) :
    effect (prelude route) initial = some ((),initial) := by
  cases route with
  | assertThrows =>
    rw [prelude,path_effect,ite_eq_left (resolves.mpr
      (.cons installed.1 (.cons installed.2.2.1 .nil)))]
  | catchError =>
    rw [prelude,path_effect,ite_eq_left (resolves.mpr
      (.cons installed.2.1 (.cons installed.2.2.1 .nil)))]

def handle (route : Route) : Objects.Completion V → Code Unit
  | .throwValue (.object i) =>
    match route with
    | .assertThrows => RegExpMatch.AccessFlow.check {inherited with base := i}
    | .catchError _ => (path syntaxPath).bind fun _ =>
      (Flow.PrototypeGraph.contains i syntaxPrototype).bind expectTrue
  | _ => .blocked "expected thrown SyntaxError"

theorem handle_effect (route) :
    effect (handle route failure) raised.2 = some ((),raised.2) := by
  cases route with
  | assertThrows =>
    change effect (RegExpMatch.AccessFlow.check inherited) raised.2 = _
    rw [check_effect,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr observed.2.2)]
  | catchError suffix =>
    change effect ((path syntaxPath).bind fun _ =>
      (Flow.PrototypeGraph.contains raised.1 syntaxPrototype).bind expectTrue) raised.2 = _
    rw [(path_effect ..).thenDo,ite_eq_left (resolves.mpr observed.1),sequence,
      Flow.PrototypeGraph.contains_effect]
    rfl

def attempt (judge : Verdict) (x : Input) (route : Route) :=
  (prelude route).bind fun _ => call judge x

theorem throw_iff {judge x route out t} :
    Runs machine (attempt judge x route) initial out t ↔
      recognized judge x = true ∧ out = failure ∧ t = raised.2 := by
  rw [Flow.Linear.runs_iff,attempt,sequence,prelude_effect]
  change effect (call judge x) initial = _ ↔ _
  rw [call_effect]
  cases recognized judge x
  · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  exact ⟨fun hit => by cases hit; exact ⟨rfl,rfl,rfl⟩,fun ⟨_,rfl,rfl⟩ => rfl⟩

theorem interrupted {judge x} (hit : recognized judge x = true)
    (route : Route) (after : V → Code (Objects.Completion V)) :
    Runs machine (next (attempt judge x route) after) initial failure raised.2 :=
  Flow.Runs.bind_iff.mpr ⟨failure,raised.2,throw_iff.mpr ⟨hit,rfl,rfl⟩,
    Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

def program (judge : Verdict) (x : Input) (route : Route) : Code Unit :=
  (attempt judge x route).bind (handle route)

def Trace (judge : Verdict) (x : Input) (route : Route) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program judge x route) initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {judge x route t} :
    Trace judge x route t ↔ recognized judge x = true ∧ t = raised.2 := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,u,inv,seen⟩
    obtain ⟨hit,rfl,rfl⟩ := throw_iff.mp inv
    rw [Flow.Linear.runs_iff,handle_effect] at seen
    cases seen
    exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩
    exact ⟨failure,raised.2,throw_iff.mpr ⟨hit,rfl,rfl⟩,Flow.Linear.runs_iff.mpr (handle_effect _)⟩

end JsProof.Test262.RegExpInvalid.ErrorFlow
