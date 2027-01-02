import FlowTypedWindowPrepare
import FlowTypedRangeHooks
import Test262TypedWindowCast

/-! Argument conversion dispatches the valueOf and toString hooks
in the actual heap. Record a call before allocating a thrown value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedRangeComposition (port models)
open Flow.TypedWindows (prepare prepare_iff)

def fail : Code Memory (Objects.Completion V) := .read fun s =>
  let (id,u) := s.allocate {prototype:=some 8}
  .write u (.done (.throwValue (.object id)))

def reply (self : V) : Nat → Setup → Code Memory (Objects.Completion V)
  | 1,_ => .done (.normal self)
  | 2,.plain n => .done (.normal (num n))
  | 6,.throwing | 7,.throwing => fail
  | _,_ => .done .typeError

def dispatch (env : Setup) : Dispatcher (List Event) Empty Empty :=
  fun fn self args => .read fun s => .write (emit s fn self args) (reply self fn env)

theorem dispatches (env : Setup) : Dispatches machine (dispatch env) (invoke env) := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff]
  rcases fn with _|_|_|_|_|_|_|_|_ <;> cases env <;> rfl

def callable (v : V) :=
  decide (v = .object 1 ∨ v = .object 2 ∨ v = .object 6 ∨ v = .object 7)

def issue (env : Setup) (w : Witness) (q : Request) :=
  prepare (port (fun _ => none) (dispatch env) callable false) w q

theorem issue_iff {out : Objects.Completion Span} :
    Trace (issue env w q) h out t ↔ Objects.TypedArrays.Window.Prepared (ops env) w q h (out,t) :=
  prepare_iff (models (dispatches env) _ callable false)

end JsProof.Test262.TypedWindowComposition
