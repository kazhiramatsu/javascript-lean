import FlowClassStringPatternObjectEntry

/-! Once a shell is allocated an abrupt conversion retains that heap.
    An absent symbol method requires converting the subject before
    constructing the new pattern. A present method receives it directly. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternObject.ObjectFlow
open Objects
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open StringPattern (Method initial)
open StringPattern.PatternFlow (convert convert_iff select selected_iff invokePlan invoked_iff)
open StringPatternBuild.BuildFlow (construct construct_iff)
open StringPatternMethods (Methods)
open Values (Text)

open RegExpProtocol (Instance)
open StringPatternMethods.MethodFlow (table models)

def after (m : Method) (s : Text) : Objects.Completion Instance → OutcomeCode V
  | .normal r => invokePlan m r (.primitive (.text s))
  | .throwValue e => .done (.throwValue e)
  | .typeError => .done .typeError

theorem after_iff {m s c h out t} :
    Flow.Runs machine (after m s c) h out t ↔ Continue m s (c,h) (out,t) := by
  constructor
  · intro run
    cases c with
    | normal => exact .normal (invoked_iff.mp run)
    | throwValue => cases run; exact .thrown
    | typeError => cases run; exact .failed
  intro ok
  cases ok with
  | normal call => exact invoked_iff.mpr call
  | thrown | failed => exact .done

def beginCall (m : Method) (b : Methods) (s : Text) : OutcomeCode V :=
  (construct (table b) (StringPatternMethods.ops b) argument).bind (after m s)

theorem begin_iff {m b s h out t} :
    Flow.Runs machine (beginCall m b s) h out t ↔ Started m b s h (out,t) := by
  rw [beginCall,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨c,u,start,finish⟩
    exact ⟨(c,u),(construct_iff (ops := StringPatternMethods.ops b) (models b)).mp start,after_iff.mp finish⟩
  rintro ⟨⟨c,u⟩,start,finish⟩
  exact ⟨c,u,(construct_iff (ops := StringPatternMethods.ops b) (models b)).mpr start,after_iff.mpr finish⟩

theorem interrupted {m b s h e t}
    (raises : StringPatternBuild.Made (StringPatternMethods.ops b) h argument
      (.throwValue e,t)) :
    Flow.Runs machine (beginCall m b s) h (.throwValue e) t :=
  begin_iff.mpr ⟨_,raises,.thrown⟩

def send (m : Method) (recv : V) : Stored → OutcomeCode V
  | .constructed r => invokePlan m r recv
  | .ordinary b => (RegExpMatch.AccessFlow.check (missing m)).bind fun _ =>
      (convert recv).bind (beginCall m b)

theorem send_iff {m v x h out t} :
    Flow.Runs machine (send m v x) h out t ↔ Dispatched m h v x (out,t) := by
  constructor
  · intro run
    cases x with
    | constructed => exact .constructed (invoked_iff.mp run)
    | ordinary =>
      obtain ⟨_,u,look,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨seen,rfl⟩ := (check_effect ..).run.mp look
      obtain ⟨_,_,text,start⟩ := Flow.Runs.bind_iff.mp rest
      exact .ordinary (checked.mp seen) (convert_iff.mp text) (begin_iff.mp start)
  intro got
  cases got with
  | constructed call => exact invoked_iff.mpr call
  | ordinary seen text start =>
    exact .bind ((check_effect ..).run.mpr ⟨checked.mpr seen,rfl⟩)
      (.bind (convert_iff.mpr text) (begin_iff.mpr start))

def request (m : Method) (x : Stored) (recv : V) : OutcomeCode V :=
  (select m recv).bind fun _ => send m recv x

theorem request_iff {m x v h out t} :
    Flow.Runs machine (request m x v) h out t ↔ Called m x h v (out,t) := by
  rw [request,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,read,call⟩
    have hit := selected_iff.mp read
    exact ⟨u,hit,hit.coercible,send_iff.mp call⟩
  rintro ⟨u,hit,_,call⟩
  exact ⟨(),u,selected_iff.mpr hit,send_iff.mpr call⟩

end JsProof.Test262.StringPatternObject.ObjectFlow
