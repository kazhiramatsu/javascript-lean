import Test262DescriptorFlow

/-! A failed redefinition carries the state reached by the completed
prefix and the failing operation. Nothing following that operation
in the try body is executed. A normal exit of the try body is outside
this fragment, even when the source omits the explicit sentinel. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts (Store Statement Action perform)
open DescriptorFlow (First callback)

inductive Normal (strict : Bool) : Store → List Action → Store → Prop where
  | done : Normal strict h [] h
  | more : perform strict h a = some (.normal value,u) → u.extra.invalid = false →
    Normal strict u tail t → Normal strict h (a :: tail) t

def Stopped (strict : Bool) (h : Store) (actions : List Action) (t : Store) :=
  ∃ prior bad remaining before,
    actions = prior ++ (bad :: remaining) ∧ Normal strict h prior before ∧
    perform strict before bad = some (.typeError,t) ∧ t.extra.invalid = false

theorem stopped {actions : List Action} (ran : First strict false h actions t) :
    Stopped strict h actions t := by
  induction ran with
  | @stop _ _ _ _ _ failed valid test =>
    obtain ⟨_,rfl⟩ | ⟨wrong,_⟩ := DescriptorFlow.expected_iff.mp test
    · exact ⟨[],_,_,_,rfl,.done,failed,valid⟩
    · cases wrong
  | @next _ a _ _ _ _ done valid _ ih =>
    obtain ⟨prior,bad,remaining,before,rfl,earlier,hit,ok⟩ := ih
    exact ⟨a :: prior,bad,remaining,before,rfl,.more done valid earlier,hit,ok⟩

theorem stop_after (prior : Normal strict h actions before)
    (hit : perform strict before bad = some (.typeError,t)) (valid : t.extra.invalid = false) :
    First strict false h (actions ++ bad :: remaining) t := by
  induction prior with
  | done => exact .stop hit valid rfl
  | more done ok _ ih => exact .next done ok (ih hit)

theorem stopped_iff :
    callback strict false h actions = some t ↔ Stopped strict h actions t := by
  rw [DescriptorFlow.callback_iff]
  constructor
  · exact stopped
  · rintro ⟨_,_,_,_,rfl,prior,hit,valid⟩
    exact stop_after prior hit valid

structure Handler where
  before : List Statement
  record : Option String
  after : List Statement
  deriving Lean.ToExpr, Repr

inductive Block where
  | plain (s : Statement)
  | attempt (actions : List Action) (handler : Handler)
  deriving Lean.ToExpr, Repr

end JsProof.Test262.DescriptorRecovery
