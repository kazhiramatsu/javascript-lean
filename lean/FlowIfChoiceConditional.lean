import FlowAnnexEvalCells
import Test262IfChoiceRule

/-!
Run a test plan with its own effects. A thrown test keeps its last
state. Otherwise only the selected continuation runs and UpdateEmpty
fills an absent value with the supplied undefined value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IfChoiceComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open TryFlow (Action Test Conditional)
variable {S V : Type} {s t : S} {undef : V} {truth : V → Bool}
  {test : Test S V} {yes no : Action S V} {r : TryFlow.Result V}
  {probe : Code S (Except V V)} {left right : Code S (TryFlow.Result V)}


def select (undef : V) (truth : V → Bool) (probe : Code S (Except V V))
    (left right : Code S (TryFlow.Result V)) : Code S (TryFlow.Result V) :=
  probe.bind fun result =>
    match result with
    | .error x => .done (.thrown x)
    | .ok x => (if truth x then left else right).bind fun out => .done (out.fill undef)

theorem select_eq (probeEq : ∀ s, effect probe s = test s)
    (leftEq : ∀ s, effect left s = yes s) (rightEq : ∀ s, effect right s = no s)
    (undef : V) (truth : V → Bool) (s : S) :
    effect (select undef truth probe left right) s = TryFlow.condition undef truth test yes no s := by
  rw [select,sequence,probeEq,TryFlow.condition]
  apply continue_eq
  rintro ⟨choice,u⟩
  cases choice with
  | error => rfl
  | ok x =>
    dsimp only
    rw [sequence]
    cases truth x
    · rw [ite_eq_right Bool.false_ne_true,rightEq]; rfl
    · rw [ite_eq_left rfl,leftEq]; rfl

theorem select_iff (probeEq : ∀ s, effect probe s = test s)
    (leftEq : ∀ s, effect left s = yes s) (rightEq : ∀ s, effect right s = no s) :
    Trace (select undef truth probe left right) s r t ↔
      Conditional undef truth test yes no s (r,t) := by
  rw [Trace,trace_iff,select_eq probeEq leftEq rightEq,TryFlow.condition_iff]

theorem thrown {x : V} (bad : Trace probe s (.error x) t) :
    Trace (select undef truth probe left right) s (.thrown x) t :=
  AnnexEvalComposition.bind_iff.mpr
    ⟨_,_,bad,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩

theorem branch {x : V} {u : S} (ok : Trace probe s (.ok x) u)
    (ran : Trace (if truth x then left else right) u r t) :
    Trace (select undef truth probe left right) s (r.fill undef) t :=
  AnnexEvalComposition.bind_iff.mpr
    ⟨_,_,ok,AnnexEvalComposition.bind_iff.mpr
      ⟨_,_,ran,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.IfChoiceComposition
