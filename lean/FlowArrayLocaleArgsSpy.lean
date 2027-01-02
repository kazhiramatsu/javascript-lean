import FlowLocaleDense
import FlowDataViewEvents
import Test262ArrayLocaleElementsArgs

/-! A spy records the supplied arguments exactly once. An element
which is null or undefined bypasses both the method lookup and its
effects on the same heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleArgsComposition
open ArrayLocaleElements.Args
open GeneratorMeta (V str ascii key)
open Values (Text)
open Objects (Object Heap)
open Flow.Linear (Code machine effect require require_eq)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
variable {p : ArrayLocaleElements.Args.Program} {v : V} {args : List V} {t : Memory}
  {reply : Text} {r : Row} {kind : ArrayLocaleElements.Args.Kind} {intl : Bool} {k : Nat}
  {h : Heap Unit} {rows : List Row}
open Flow.LocaleInvocation (invoke invoked Methods Models localArray local_iff)
open Flow.LocaleSchedule (ordinary ordinary_trace)

def fire : Flow.OrdinaryAccess.Dispatcher (Option (List V)) Empty Empty :=
  fun _ _ _ => .done .typeError

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire
    (fun _ _ _ h => (.typeError,h)) := fun _ _ _ => Implements.done _

def method (i : Nat) (self : V) (args : List V) : Code Memory (Objects.Completion V) :=
  require (i = 1 ∧ self = .object 0) <| .read fun s =>
    require (s.extra.isNone && args.isEmpty) <|
    .write {s with extra:=some args} (.done (.normal (str "ok")))

theorem method_eq (i self args h) :
    effect (method i self args) h = observer.call h i self args := by
  rw [method,require_eq]
  by_cases good : i = 1 ∧ self = .object 0
  · unfold observer
    dsimp only
    rw [guard,ite_eq_left good]
    dsimp only [pure,Option.bind_eq_bind,Option.bind_some]
    rw [effect,require_eq]
    rfl
  · unfold observer
    dsimp only
    rw [guard,ite_eq_right good]
    rfl

def hooks : Methods (Option (List V)) :=
  ⟨fun i k self => Flow.OrdinaryAccess.get fire i k self 4,method⟩

theorem models : Models hooks observer := by
  refine ⟨fun i k v => Flow.OrdinaryAccess.get_iff dispatches i k v 4,?_⟩
  intro i v args h out t
  rw [Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t)) (method_eq i v args h)).to_iff

def Ran (v : V) (args : List V) (t : Memory) (reply : Text) :=
  let m := localArray (Objects.ArrayJoin.Dense.array id [v]) 4 observer hooks labelKey
  ∀ sep, Trace (ordinary m (.object 4) sep args) initial (.normal reply,1) t

theorem ran_iff : Ran v args t reply ↔ Seen v args t reply :=
  forall_congr' fun _ => ordinary_trace (local_iff models _ _ _)

def Expect (intl : Bool) (r : Row) : ArrayLocaleElements.Args.Kind → Prop
  | .undefined => Ran .undef (parameters intl r.actual) initial []
  | .null => Ran (.primitive .null) (parameters intl r.actual) initial []
  | .callback =>
    Trace (invoke observer hooks (.object 0) labelKey (parameters intl r.actual)) initial
      (.normal (str "ok")) final ∧
    Ran (.object 0) (parameters intl r.actual) final (ascii "ok")

theorem expect_iff : Expect intl r kind ↔ Assertion intl r kind := by
  cases kind with
  | undefined | null => exact ran_iff
  | callback => exact and_congr (invoked models) ran_iff

end JsProof.Test262.ArrayLocaleArgsComposition
