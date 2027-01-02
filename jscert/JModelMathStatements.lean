import JModelMathExpression
import JModelSeries
import JModelAsyncMachine
import FlowSeries

/-!
An assignment changes the current bindings only after its right hand
side is evaluated. An assertion compares the two evaluated data and
keeps the environment. No empty script can satisfy the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.MathExpression
open Test262 MathExact Flow.Linear
open AsyncMachine (Ends)
variable {s t : Scope} {cmd : Statement} {xs : List Statement}

def statement : Statement → Code Scope Unit
  | .set declare name term => .read fun env =>
    if !(declare || (env.lookup name).isSome) then .blocked "unbound assignment"
    else (expression term).bind fun d => .write ((name,d)::env) (.done ())
  | .expect actual expected =>
    (expression actual).bind fun x =>
    (expression expected).bind fun y =>
      if x = y then .done () else .blocked "SameValue assertion failed"

theorem step_iff : Ends (statement cmd) s () t ↔ step s cmd = some t := by
  rw [AsyncMachine.relation,runs_iff]
  cases cmd with
  | set d name term =>
    rw [statement,step,effect]
    cases !(d || (s.lookup name).isSome) with
    | true => constructor <;> intro bad <;> cases bad
    | false =>
      change effect ((expression term).bind _) s = _ ↔ _
      rw [sequence,expression_eq s term]
      cases eval s term with
      | none => constructor <;> intro bad <;> cases bad
      | some v => constructor <;> intro ok <;> cases ok <;> rfl
  | expect a b =>
    rw [statement,step,sequence,expression_eq s a]
    cases eval s a with
    | none => constructor <;> intro bad <;> cases bad
    | some x =>
      change effect ((expression b).bind _) s = _ ↔ _
      rw [sequence,expression_eq s b]
      cases eval s b with
      | none => constructor <;> intro bad <;> cases bad
      | some y =>
        change effect (if x = y then Flow.Plan.done () else _) s = _ ↔
          (if x = y then some s else none) = some t
        by_cases same : x = y
        · rw [ite_eq_left same,ite_eq_left same]
          constructor <;> intro ok <;> cases ok <;> rfl
        · rw [ite_eq_right same,ite_eq_right same]
          constructor <;> intro bad <;> cases bad

def block (xs : List Statement) : Code Scope Unit := Flow.Series.compile statement xs

theorem nil : Ends (block []) s () t ↔ s = t :=
  Flow.VM.execution_iff.trans Flow.Series.empty

theorem cons : Ends (block (cmd::xs)) s () t ↔
    ∃ u, step s cmd = some u ∧ Ends (block xs) u () t := by
  rw [block,AsyncMachine.relation,Flow.Series.cons]
  exact exists_congr fun _ => and_congr (Flow.VM.execution_iff.symm.trans step_iff)
    Flow.VM.execution_iff.symm

theorem path (tr : Ends (block xs) s () t) : Series.Path MathExact.Step s xs t := by
  induction xs generalizing s with
  | nil => exact Series.empty.mpr (nil.mp tr)
  | cons x more ih =>
    obtain ⟨u,hit,tail⟩ := cons.mp tr
    exact Series.cons.mpr ⟨u,stepped hit,ih tail⟩

def Final (xs : List Statement) := ∃ prior a b, xs = prior ++ [.expect a b]

def Complete (s : Scope) (xs : List Statement) (t : Scope) :=
  Final xs ∧ Series.Path MathExact.Step s xs t

theorem final_test (done : Complete s xs t) :
    ∃ prior a b d, xs = prior ++ [.expect a b] ∧
      Series.Path MathExact.Step s prior t ∧ Evaluated t a d ∧ Evaluated t b d := by
  obtain ⟨⟨prior,a,b,rfl⟩,run⟩ := done
  obtain ⟨u,pre,last⟩ := Series.split.mp run
  cases Series.one.mp last with
  | expect left right => exact ⟨prior,a,b,_,rfl,pre,left,right⟩

theorem steps : Steps s xs ↔ ∃ t, Complete s xs t := by
  constructor
  · intro ok
    induction ok with
    | done hit => exact ⟨_,⟨[],_,_,rfl⟩,Series.one.mpr hit⟩
    | more head _ ih =>
      obtain ⟨z,⟨pre,a,b,rfl⟩,run⟩ := ih
      exact ⟨z,⟨_::pre,a,b,rfl⟩,Series.cons.mpr ⟨_,head,run⟩⟩
  · rintro ⟨z,ok⟩
    obtain ⟨pre,a,b,d,rfl,run,left,right⟩ := final_test ok
    clear ok
    induction pre generalizing s with
    | nil =>
      cases Series.empty.mp run
      exact .done (.expect left right)
    | cons x rest ih =>
      obtain ⟨u,hit,tail⟩ := Series.cons.mp run
      exact .more hit (ih tail)

end JsProof.JSCert.Registered.MathExpression
