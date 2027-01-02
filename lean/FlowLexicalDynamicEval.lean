import FlowLexicalDynamicFrame
import FlowEvalInterval

/-!
Early rejection examines the directive and whether the caller's mode
is inherited. Otherwise search the declarative interval. An indirect
call removes local arguments on entry and restores that slot on return,
committing the global updates of the callee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}


def execute (direct : Bool) (act : Statement) : Code Frame LexicalDynamic.Answer :=
  .read fun prior =>
  .write (if direct then prior else {prior with arguments := none}) <|
    (step true act).bind fun value =>
      .read fun t =>
      .write (if direct then t else {prior with global := t.global})
        (.done (.normal (value.getD .undef)))

theorem execute_eq (direct : Bool) (act : Statement) (s : Frame) :
    effect (execute direct act) s =
      (LexicalDynamic.step true act (if direct then s else {s with arguments := none}) >>=
        fun result => some (.normal (result.1.getD .undef),
          if direct then result.2 else {s with global := result.2.global})) := by
  rw [execute,effect,effect,sequence,step_eq]; rfl

def perform (direct caller : Bool) (b : LexicalDynamic.Body) : Code Frame LexicalDynamic.Answer :=
  if early (if direct then .direct else .indirect) caller b then .done .syntaxError
  else (EvalInterval.route false [[]] b.statement.target.name).bind fun dest =>
    if dest = .caller then execute direct b.statement else .blocked "unexpected eval placement"

theorem perform_eq (direct caller : Bool) (b : LexicalDynamic.Body) (s : Frame) :
    effect (perform direct caller b) s = LexicalDynamic.perform direct caller b s := by
  rw [perform,LexicalDynamic.perform]
  cases early (if direct then .direct else .indirect) caller b with
  | true => rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,sequence,EvalInterval.route_eq]
    exact execute_eq direct b.statement s

theorem perform_iff : Trace (perform direct caller b) s out t ↔
    LexicalDynamic.Performed direct caller b s out t := by
  rw [Trace,trace_iff,perform_eq,LexicalDynamic.perform_iff]

theorem rejected (bad : b.directive = true ∨ (direct = true ∧ caller = true)) :
    Trace (perform direct caller b) s .syntaxError s := by
  rw [Trace,trace_iff,perform_eq]
  exact LexicalDynamic.rejected _ _ _ _ bad

theorem indirect_local (ran : Trace (perform false caller b) s out t) :
    t.arguments = s.arguments := by
  rcases perform_iff.mp ran with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> rfl

end JsProof.Test262.LexicalDynamicComposition
