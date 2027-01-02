import FlowClassicForRun
import FlowLinearIsolate
import FlowAnnexEvalCells
import Test262LexicalForRun

/-!
Apply each lexical operation to the first lane and then to the optional
second lane. A guard capture occurs even on the final false test.
An update capture occurs after copying but before incrementing the
current value. An initializer closure keeps its original address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ClassicForComposition (Execution Models Actions)
open LexicalFor (Local Phase Ref capture push origin flag start final pushed)
open JumpLet (Frame)
variable {phase : LexicalFor.Phase} {n k offset : Nat}


def both (action : Code Local Unit) : Code LexicalFor.State Unit :=
  .read fun s =>
    (isolate s.a action).bind fun left =>
      .write {s with a := left.2} <|
        match s.b with
        | none => .done ()
        | some right =>
          (isolate right action).bind fun out =>
            .write ⟨left.2,some out.2⟩ (.done ())

theorem both_eq {action : Code Local Unit} {f : Local → Local}
    (law : ∀ s, store action s = some (f s)) (s : LexicalFor.State) :
    store (both action) s = some (s.transform f) := by
  rcases s with ⟨a,b⟩
  rw [both,store_read,store_bind,isolate_eq,store_effect,law]
  cases b with
  | none => rfl
  | some right =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_write,store_bind,isolate_eq,store_effect,law]; rfl

def captureNow : Code Local Unit := modify fun s => push s (capture s.current)
def condition (p : LexicalFor.Phase) : Code Local Unit :=
  if p = .guard then captureNow else .done ()
def statement : LexicalFor.Phase → Code Local Unit
  | .initializer => modify fun s => push s s.seed
  | .body => captureNow
  | _ => .done ()
def increment (p : LexicalFor.Phase) : Code Local Unit :=
  (if p = .update then captureNow else .done ()).bind fun _ =>
    modify fun s => {s with current := s.current.bump 0}

theorem condition_eq (p : LexicalFor.Phase) (s : Local) :
    store (condition p) s = some (LexicalFor.condition p s) := by cases p <;> rfl

theorem statement_eq (p : LexicalFor.Phase) (s : Local) :
    store (statement p) s = some (LexicalFor.statement p s) := by cases p <;> rfl

theorem increment_eq (p : LexicalFor.Phase) (s : Local) :
    store (increment p) s = some (LexicalFor.increment p s) := by cases p <;> rfl

def producer (p : LexicalFor.Phase) (limit : Nat) : Actions LexicalFor.State where
  init := .done (.ok ())
  copy := (both (modify LexicalFor.copy)).bind fun _ => .done (.ok ())
  test := (both (condition p)).bind fun _ => .read fun s =>
    .done (.ok (flag (decide (s.a.current.index < limit))))
  body := .read fun s => (both (statement p)).bind fun _ => .done (.normal (pushed p s))
  increment := (both (increment p)).bind fun _ => .done (.ok ())

theorem producer_models (p : LexicalFor.Phase) (limit : Nat) :
    Models (producer p limit) (LexicalFor.loop p limit) := by
  constructor
  · intro s; rfl
  · intro s
    dsimp only [producer]
    rw [sequence,store_effect,both_eq (modify_eq LexicalFor.copy)]; rfl
  · intro s
    dsimp only [producer]
    rw [sequence,store_effect,both_eq (condition_eq p)]
    cases p <;> rfl
  · intro s
    dsimp only [producer]
    rw [effect,sequence,store_effect,both_eq (statement_eq p)]; rfl
  · intro s
    dsimp only [producer]
    rw [sequence,store_effect,both_eq (increment_eq p)]; rfl

theorem produced (p : LexicalFor.Phase) (n : Nat) (other : Option Nat) :
    ∃ last, Execution (producer p n) [] (n+1) (LexicalFor.start other)
      ⟨.test,.normal (some last),final p n other⟩ := by
  obtain ⟨last,exec⟩ := LexicalFor.execution p n other
  exact ⟨last,(ClassicForComposition.execution_iff (producer_models p n)).mpr exec⟩

end JsProof.Test262.LexicalForComposition
