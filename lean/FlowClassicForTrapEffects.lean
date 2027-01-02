import FlowClassicForFinish
import Test262ClassicForTrapRun

/-!
Thrown payloads occupy a slot in the current frame. Initializer writes
occur separately, so the test can observe both assignments. A body
declaration survives an abrupt increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForTrapComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Answer finishAt continue_iff)
open ClassicForTrap (Setup Work Slots nextCount setBody)
open ForOf (Fault Exit Scalar)
open Values (Text)
abbrev World := ClassicForTrap.Frame
variable {c : ClassicForTrap.Code} {n : Nat} {r : ClassicFor.Final World}


def raise (v : Scalar) {A : Type} (out : A) : Code World A :=
  .read fun s => .write {s with payload := some v} (.done out)

def setup : Setup → Code World (Except Fault Unit)
  | .absent => .done (.ok ())
  | .trap text => raise (.text text) (.error .ordinary)
  | .pair a b => .read fun s =>
    .write {s with store := {s.store with left := some a}} (.read fun t =>
      .write {t with store := {t.store with right := some b}} (.done (.ok ())))

def body : Work → Code World Exit
  | .trap text => raise (.text text) (.raised .ordinary)
  | .declare v => .read fun s => .write (setBody v s) (.done (.normal none))
  | .assign v => .read fun s => .write (setBody v s) (.done (.normal (some (.text v))))

def phase {A : Type} (value : A) : Option Text → Code World (Except Fault A)
  | none => .done (.ok value)
  | some text => raise (.text text) (.error .ordinary)

def machine (init : Setup) (test : Option Text) (work : Work) (inc : Option Text) :
    Actions World where
  init := setup init
  copy := .done (.ok ())
  test := phase (.primitive (.flag true)) test
  body := body work
  increment := phase () inc

theorem machine_models (init test work inc) :
    Models (machine init test work inc) (ClassicForTrap.machine init test work inc) := by
  refine ⟨?_,fun _ => rfl,?_,?_,?_⟩
  · intro s; cases init <;> rfl
  · intro s; cases test <;> rfl
  · intro s; cases work <;> rfl
  · intro s; cases inc <;> rfl

def counter (limit x : Nat) : Actions World where
  init := .done (.ok ())
  copy := .done (.ok ())
  test := .done (.ok (.primitive (.flag true)))
  body := .read fun s => .write (nextCount s) (.read fun t =>
    if limit < t.store.counter then raise (.num x) (.raised .ordinary)
    else .done (.normal (some .undef)))
  increment := .done (.ok ())

theorem counter_models (limit x) :
    Models (counter limit x) (ClassicForTrap.spinning limit x) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro s
  dsimp only [counter,ClassicForTrap.spinning,ClassicForTrap.exercise]
  rw [effect,effect,effect]
  by_cases reached : limit < (nextCount s).store.counter
  · rw [ite_eq_left reached,ite_eq_left reached]; rfl
  · rw [ite_eq_right reached,ite_eq_right reached]; rfl

def compile : ClassicForTrap.Code → Actions World
  | .init x t work inc => machine (.trap x) t work inc
  | .test a b x work inc => machine (.pair a b) (some x) work inc
  | .body x inc => machine .absent none (.trap x) inc
  | .change v x => machine .absent none (.declare v) (some x)
  | .count limit x => counter limit x

theorem models (c : ClassicForTrap.Code) : Models (compile c) c.loop := by
  cases c with
  | count => exact counter_models ..
  | _ => exact machine_models ..

theorem exact_cost :
    Execution (compile c) [] n {} r ↔ n = c.cost ∧ r = c.result :=
  (execution_iff (models c)).trans ClassicForTrap.characterize

end JsProof.Test262.ClassicForTrapComposition
