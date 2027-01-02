import JModelIteratorLazyCallback

/-!
A drop helper can advance without fetching value. The decision comes from the current cursor. An abrupt outer step exits directly, while an inner failure unwinds the outer record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorLaziness
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.Helper (Cursor Closure Point Event Yielded action failure)
open Iteration (Move)
open IteratorReturn (close close_eq)
open IteratorConversion (V)
variable {S : Type} {f : Closure S} {c : Cursor} {p : Point} {h u : Heap S} {e : Event}

def step (ops : Hooks S) (want : Bool) (r : Record) : Code (Heap S) Move :=
  (Flow.Iteration.nextValue (Iteration.operations ops want r.iterator 0) r).bind
    Flow.TypedSequence.classify

theorem step_eq (ops : Hooks S) (want : Bool) (r : Record) (h : Heap S) :
    effect (step ops want r) h = Iteration.step ops want r h := by
  rw [step,sequence,Flow.Iteration.next_effect,Iteration.step]
  cases Spread.stepValue (Iteration.operations ops want r.iterator 0) r h with
  | item => rfl
  | stop exit t =>
    cases exit with
    | exhausted => rfl
    | abrupt atOp why => cases why <;> rfl

theorem step_iff {ops : Hooks S} {want : Bool} {r : Record} {v : Move} :
    Ends (step ops want r) h v u ↔ Iteration.Moved ops want r h (v,u) := by
  rw [relation,Flow.Linear.runs_iff,step_eq,Iteration.step_iff]

def outerResult (f : Closure S) (c : Cursor) : Move → Code (Heap S) Event
  | .failed _ why => .done (.endAt c (failure why))
  | .exhausted => .done (.endAt c (.normal none))
  | .item v => accept f c v

def innerResult (f : Closure S) (c : Cursor) (r : Record) : Move → Code (Heap S) Event
  | .failed _ why => unwind f c (failure why)
  | .exhausted => .done (.more ⟨c.advance,none⟩)
  | .item v => .done (.endAt c (.normal (some ⟨v,some r⟩)))

def tick (f : Closure S) (p : Point) : Code (Heap S) Event :=
  match action p with
  | .initialClose => unwind f p.cursor (.normal none)
  | .stepOuter want => (step f.hooks want f.outer).bind (outerResult f p.cursor)
  | .stepInner r => (step f.hooks true r).bind (innerResult f p.cursor r)

theorem tick_eq (f : Closure S) (p : Point) (h : Heap S) :
    effect (tick f p) h = Iteration.Helper.tick f h p := by
  rw [tick,Iteration.Helper.tick]
  cases action p with
  | initialClose => exact unwind_eq _ _ _ _
  | stepOuter want =>
    dsimp only
    rw [sequence,step_eq]
    apply continue_eq
    rintro ⟨move,t⟩
    cases move with
    | item => exact accept_eq _ _ _ _
    | _ => rfl
  | stepInner r =>
    dsimp only
    rw [sequence,step_eq]
    apply continue_eq
    rintro ⟨move,t⟩
    cases move with
    | failed => exact unwind_eq _ _ _ _
    | _ => rfl

theorem tick_iff : Ends (tick f p) h e u ↔ Iteration.Helper.Transition f h p (e,u) := by
  rw [relation,Flow.Linear.runs_iff,tick_eq,Iteration.Helper.tick_iff]

end JsProof.JSCert.Registered.IteratorLaziness
