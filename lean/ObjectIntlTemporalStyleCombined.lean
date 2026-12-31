import ObjectIntlTemporalStyleVisible

/-!
The datetime program also checks both sets of fields when both
styles are supplied. For the other four plain values the combined
case compares against a previously saved formatter result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open Values (Text)

theorem together (d t) : ready .dateTime (.both d t) = true := by
  cases d <;> cases t <;> kernel_rfl

theorem visible (s r) : Visible (display s r) (expectations s r) := by
  apply sound
  cases r with
  | date d => exact dateStyle s d
  | time t => exact timeStyle s t
  | both d t =>
    cases s with
    | dateTime => exact together d t
    | _ => rfl

inductive Test where
  | throws
  | same (reference : Request)
  | appears (hints : List Hint)
  deriving Repr, Lean.ToExpr, DecidableEq

def observe (s : Shape) : Request → Test
  | .date d => if s = .time then .throws else .appears (expectations s (.date d))
  | .time t => if s = .dateTime ∨ s = .time then .appears (expectations s (.time t)) else .throws
  | .both d t => if s = .dateTime then .appears (expectations s (.both d t))
      else .same (shortened s d t)

def Correct (execute : Request → Completion Text) (r : Request) : Test → Prop
  | .throws => execute r = .typeError
  | .same before => ∃ text, execute r = .normal text ∧ execute before = .normal text
  | .appears hints => ∃ text, execute r = .normal text ∧ Visible text hints

theorem correct (s r) : Correct (run s) r (observe s r) := by
  cases r with
  | date d =>
    cases s with
    | time => rfl
    | _ => exact ⟨_,rfl,visible _ _⟩
  | time t =>
    cases s with
    | dateTime | time => exact ⟨_,rfl,visible _ _⟩
    | _ => rfl
  | both d t =>
    cases s with
    | dateTime => exact ⟨_,rfl,visible _ _⟩
    | _ => exact ⟨_,rfl,rfl⟩

end JsProof.Objects.Intl.TemporalStyle
