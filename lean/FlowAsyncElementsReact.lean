import FlowAsyncElementsCallback
import FlowJobQueue

/-! The receiver and its ordinary heap are a component of the queue
    state. A method may issue further calls while its reaction is active.
    Class writes preserve the ledger and the deferred return. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job Queue Ledger)
abbrev World := Queue Store
abbrev Turn := Async.Job Job
abbrev Request := Sum Dispatch Signal
abbrev Response := Sum Reply (List Turn)
abbrev Code := Flow.Plan World Request Response
abbrev System := Flow.System World Request Response

def classes : Flow.Component Store Dispatch Reply World Request Response where
  view w := w.heap
  put w h := {w with heap := h}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := .inl
  pack := .inl
  unpack | .inl r => some r | _ => none
  roundtrip _ := rfl

def Completes (m : System) (code : Code Unit) (w : World) (out : Option World) :=
  ∀ {t}, Runs m code w () t ↔ out = some t

def expect {A : Type} (o : Option A) (k : A → Code Unit) : Code Unit :=
  match o with
  | none => .blocked "invalid promise state"
  | some a => k a

variable {m : System} {w u : World} {result : Option World} {code : Code Unit}

theorem Completes.blocked {msg : String} : Completes m (.blocked msg) w none := by
  intro t
  constructor <;> intro bad <;> cases bad

theorem Completes.read {k : World → Code Unit} (ok : Completes m (k w) w result) :
    Completes m (.read k) w result := fun {_} => Runs.read_iff.trans ok

theorem Completes.write (ok : Completes m code u result) :
    Completes m (.write u code) w result := fun {_} => Runs.write_iff.trans ok

theorem Completes.stop : Completes m (.write u (.done ())) w (some u) := by
  intro t
  rw [Runs.write_iff,Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Completes.expect {A : Type} (o : Option A) {k : A → Code Unit}
    {op : A → Option World} (rest : ∀ x, Completes m (k x) w (op x)) :
    Completes m (expect o k) w (o >>= op) := by
  cases o with
  | none => exact blocked
  | some x => exact rest x

theorem Completes.classCall (fit : classes.Fits machine m)
    {c : ProgramStep Unit} {next : Store → Option World} {op : Option Store}
    (first : Updates c w.heap op)
    (after : ∀ h, Completes m code {w with heap := h} (next h)) :
    Completes m ((classes.lift id c).bind fun _ => code) w (op >>= next) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,call,rest⟩
    obtain ⟨⟨⟩,h,run,_,rfl⟩ := (fit.iff id).mp call
    rw [first.mp run]
    exact (after h).mp rest
  · cases got : op with
    | none => intro bad; cases bad
    | some h =>
      exact fun run => ⟨(),_,fit.forward id (first.mpr got) rfl,(after h).mpr run⟩

end JsProof.Test262.AsyncElementsComposition
