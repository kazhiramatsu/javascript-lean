import FlowEffect
import Test262ComputedAbruptConversion

/-! A reply carries the completion and the ordered observable events.
    The VM state carries the heap, including any exception allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

structure Request where
  code : KeyAbrupt.Callable
  receiver : JSVal

structure Reply where
  status : Except Fault JSVal
  events : List Event := []

abbrev Task := Flow.Plan Store Request Reply
abbrev Step := Task Reply
abbrev Meaning := Store → Option Evaluation

def Reply.atHeap (v : Reply) (h : Store) : Evaluation := ⟨v.status,h,v.events⟩
def reply (x : Evaluation) : Reply := ⟨x.result,x.events⟩

def returning (v : JSVal) : Step := .done ⟨.ok v,[]⟩
def typeError : Step := .done ⟨.error .typeError,[]⟩

def raise : Step :=
  .read fun h =>
  match throwHarness h [] with
  | (.throwValue v,after) => .write after (.done ⟨.error (.thrown v),[]⟩)
  | _ => .blocked "unsupported harness completion"

def body (receiver : JSVal) : KeyAbrupt.Callable → Step
  | .builtinToString => returning (.primitive (.text ((bytes "[object Object]").map Char.toNat)))
  | .builtinValueOf => returning receiver
  | .closure .raising => raise
  | .closure (.returningNumber n) => returning (number n)
  | .closure .returningObject =>
    .read fun h =>
      let (id,t) := h.allocate plain
      .write t (returning (.object id))

def expand : Flow.Expansion Store Request Reply := fun q => body q.receiver q.code
abbrev machine := Flow.plain expand

def Models (step : Step) (f : Meaning) : Prop :=
  ∀ {s v t}, Runs machine step s v t ↔ f s = some (v.atHeap t)

theorem Models.at {step : Step} {f : Meaning} {s : Store} {o : Evaluation}
    (ok : Models step f) (ran : f s = some o) :
    Runs machine step s (reply o) o.store := ok.mpr ran

theorem done (v : Reply) : Models (.done v) (fun h => some (v.atHeap h)) := by
  intro s out t
  constructor
  · intro ok; cases ok; rfl
  · cases v; cases out; intro eq; cases eq; exact .done

theorem normal (v : JSVal) : Models (returning v) (fun h => some (KeyAbrupt.returning h v)) :=
  done _

theorem failed : Models typeError (fun h => some (KeyAbrupt.typeError h)) := done _

theorem raise_iff : Models raise KeyAbrupt.raise := by
  intro s out t
  rw [raise,Runs.read_iff,KeyAbrupt.raise]
  rcases throwHarness s [] with ⟨status,u⟩
  cases status with
  | throwValue v => rw [Runs.write_iff]; exact done _
  | _ => exact ⟨fun ok => (by cases ok),fun bad => by cases bad⟩

theorem body_iff (c : KeyAbrupt.Callable) (receiver : JSVal) :
    Models (body receiver c) (KeyAbrupt.body c receiver) := by
  intro s out t
  cases c with
  | builtinToString | builtinValueOf => exact normal _
  | closure b =>
    cases b with
    | raising => exact raise_iff
    | returningNumber => exact normal _
    | returningObject =>
      rw [body,Runs.read_iff,Runs.write_iff]
      exact normal _

def invoke (c : KeyAbrupt.Callable) (receiver : JSVal) : Step :=
  .request ⟨c,receiver⟩ .done

theorem invoke_iff (c : KeyAbrupt.Callable) (receiver : JSVal) :
    Models (invoke c receiver) (KeyAbrupt.body c receiver) := by
  intro s out t
  rw [invoke,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,ran,done⟩
    cases done
    exact (body_iff _ _).mp ran
  · exact fun ok => ⟨trivial,_,_,(body_iff _ _).mpr ok,.done⟩

end JsProof.Test262.Classes.KeyAbruptFlow
