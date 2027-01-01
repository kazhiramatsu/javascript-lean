import FlowClassShadowInit

/-! Reserve all declarations on entry, including those after a failing
    action. The type-error branch resumes with caller locals and callee nodes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShadow.ShadowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.RequestFree (embed)
open DescriptorScripts (V Store State Scalar Action)

def prepare {α : Type} (entry : Store → α → Store) (x : α) : Code Unit :=
  .read fun s => .write (entry s x) (.done ())

theorem prepare_all {α : Type} (entry : Store → α → Store) (xs : List α) (h) :
    effect (Flow.Series.compile (prepare entry) xs) h = some ((),xs.foldl entry h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    rw [Flow.Series.compile,sequence]
    exact ih (entry h c)

def catchType (strict : Bool) : List Command → Code Unit
  | [] => .blocked "type error expected"
  | c :: cs => (perform strict c).bind fun result => .read fun t =>
      insist (!t.extra.invalid) <| match result with
      | .normal _ => catchType strict cs
      | .typeError => .done ()
      | .throwValue _ => .blocked "unexpected exception"

theorem catch_effect (strict cs h) :
    effect (catchType strict cs) h = (first strict h cs).map receipt := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    rw [catchType,first]
    apply Flow.Linear.Gate.value (perform_effect strict c h)
    intro status t
    rw [effect]
    apply allow
    intro _
    cases status with
    | normal _ => exact ih t
    | _ => rfl

theorem caught {strict cs h t} :
    Runs machine (catchType strict cs) h () t ↔ First strict h cs t := by
  exact (Flow.Linear.Commands.exact_run (catch_effect ..)).trans first_iff

def invoke (strict : Bool) (cs : List Command) : Code Unit :=
  .read fun h =>
  (Flow.Series.compile (prepare reserve) cs).bind fun _ =>
  (catchType strict cs).bind fun _ =>
    .read fun u => .write (leave h u) (.done ())

theorem invoke_effect (strict cs h) :
    effect (invoke strict cs) h = (callback strict h cs).map receipt := by
  rw [invoke,effect,sequence,prepare_all,callback]
  dsimp only [Option.bind_eq_bind,Option.bind_some,enter]
  rw [sequence,catch_effect]
  cases first strict (List.foldl reserve h cs) cs <;> rfl

theorem invoked {strict cs h t} :
    Runs machine (invoke strict cs) h () t ↔
      ∃ u, First strict (enter h cs) cs u ∧ leave h u = t := by
  exact (Flow.Linear.Commands.exact_run (invoke_effect ..)).trans callback_iff

end JsProof.Test262.ArrayShadow.ShadowFlow
